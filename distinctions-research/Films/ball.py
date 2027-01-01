"""Draw the coordinates of a single memory with an orthographic camera.

Python 3, NumPy, Pycairo, FFmpeg. See the accompanying transcript for
the derivation and the formal source. No downloaded assets are used.
"""

import argparse
import math
import subprocess
import sys
from pathlib import Path

import cairo
import numpy as np

HERE = Path(__file__).resolve().parent
WIDTH, HEIGHT = 1600, 900
FPS, SECONDS = 24, 60
INK = "102834"
PAPER = "F9F7EF"
TEAL = "006C68"
CINNABAR = "BE4428"
SLATE = "415C60"
TITLE = "Noto Serif Display"
SANS = "Lato"
MATH = "Liberation Serif"


def rgb(code):
    return tuple(b / 255 for b in bytes.fromhex(code))


def ease(t, start, end):
    x = min(1., max(0., (t - start) / (end - start)))
    return x**3 * (10. + x * (-15. + 6. * x))


def track(t, keys):
    value = keys[0][1]
    for (a, x), (b, y) in zip(keys, keys[1:]):
        value += (y - x) * ease(t, a, b)
    return value


def unit(angle):
    return np.array([math.sin(math.radians(angle)), 0., math.cos(math.radians(angle))])


def model(t):
    # v is the unchanging world-space surface point from second 27 onward.
    angle = track(t, [(0, 68), (4.1, 58), (6.2, 0), (14, 0),
                      (16.5, 90), (22.5, 90), (26.8, 60)])
    signed_radius = track(t, [(7.1, 1), (10.2, -1), (11.6, -1), (13.8, 0),
                              (16.8, 0), (19.8, 1)])
    tilt = -60 * ease(t, 40.8, 45.0)
    u, v = unit(tilt), signed_radius * unit(angle)
    h = np.dot(u, v)
    assert np.isclose(np.linalg.norm(u), 1) and np.linalg.norm(v) <= 1.000001
    return u, v, h, (1 + h) / 2


class Plate:
    """Cairo paths use page coordinates. All model paths begin in R³."""

    def __init__(self, t, width=WIDTH, poster=False):
        self.poster = poster
        self.t = t
        self.opacity = 1.
        self.page = cairo.ImageSurface(cairo.FORMAT_RGB24, width, width * 9 // 16)
        self.g = g = cairo.Context(self.page)
        g.scale(width / WIDTH, width / WIDTH)
        g.set_line_cap(cairo.LINE_CAP_ROUND)
        g.set_line_join(cairo.LINE_JOIN_ROUND)
        self.ink(PAPER)
        g.paint()
        yaw = math.radians(track(t, [(0, 51), (8, -4), (16, -28), (22, 35),
                                     (28, 0), (51, 0), (60, -48)]))
        elevation = math.radians(track(t, [(0, 27), (6, 14), (11, 9),
                                           (18, 27), (24, 18), (28.5, 0),
                                           (51, 0), (60, 26)]))
        if poster:
            yaw, elevation = math.radians(31), math.radians(21)
        self.cx, self.cy = 1140., 448.
        self.r = 294 + 20 * (1 - ease(t, 0, 5))
        co, si = math.cos(yaw), math.sin(yaw)
        ce, se = math.cos(elevation), math.sin(elevation)
        self.camera = np.array([[co, si, 0], [si * se, -co * se, -ce],
                                [si * ce, -co * ce, se]])
        assert np.allclose(self.camera @ self.camera.T, np.eye(3))
        self.u, self.v, self.h, self.p = model(t)
        self.pole = self.xyz(self.u)
        self.base = self.xyz(-self.u)
        self.state = self.xyz(self.v)
        self.foot = self.xyz(self.h * self.u)
        self.o = np.array([self.cx, self.cy])
        self.horizontal = np.cross([0, 1, 0], self.u)
        self.depth = np.array([0, 1, 0])

    def ink(self, color, alpha=1.):
        self.g.set_source_rgba(*rgb(color), alpha * self.opacity)

    def xyz(self, v):
        return self.r * (self.camera @ v)[:2] + np.array([self.cx, self.cy])

    def text(self, x, y, s, size, color=INK, face=SANS, *, bold=False,
             italic=False, space=0, align=0., alpha=1., maxwidth=None):
        g = self.g
        g.select_font_face(face, cairo.FONT_SLANT_ITALIC if italic else cairo.FONT_SLANT_NORMAL,
                           cairo.FONT_WEIGHT_BOLD if bold else cairo.FONT_WEIGHT_NORMAL)
        g.set_font_size(size)
        width = (sum(g.text_extents(c).x_advance for c in s) + (len(s) - 1) * space
                 if space else g.text_extents(s).x_advance)
        if maxwidth is not None and width > maxwidth:
            raise ValueError(f"Line too wide by {width - maxwidth} in {s}")
        self.ink(color, alpha)
        x -= align * width
        g.move_to(x, y)
        if space:
            for c in s:
                g.show_text(c)
                g.rel_move_to(space, 0)
        else:
            g.show_text(s)
        return x + width

    def line(self, a, b, color=INK, width=1.5, alpha=1., dashed=False):
        g = self.g
        g.set_line_width(width)
        self.ink(color, alpha)
        g.move_to(*a)
        g.line_to(*b)
        if dashed:
            g.set_dash([7, 8])
        g.stroke()
        if dashed:
            g.set_dash([])

    def dot(self, p, radius, color, alpha=1.):
        self.ink(color, alpha)
        self.g.arc(*p, radius, 0., math.tau)
        self.g.fill()

    def ellipse(self, center, axis, other, a=0., b=math.tau):
        """Orthographically project a circular arc onto the page.

        Avoid a singular coordinate transform for a circle seen edge-on.
        """
        g = self.g
        u, v = self.r * (self.camera @ np.stack([axis, other]).T).T[:, :2]
        x, y = self.xyz(center)
        g.new_path()
        if abs(u[0]*v[1] - u[1]*v[0]) < .00001:
            t = np.linspace(a, b, 41)
            p = np.stack([np.cos(t), np.sin(t)], axis=1) @ np.stack([u, v])
            g.move_to(x+p[0,0], y+p[0,1])
            for dx, dy in p[1:]:
                g.line_to(x+dx, y+dy)
        else:
            g.save()
            g.transform(cairo.Matrix(*u, *v, x, y))
            g.arc(0., 0., 1., a, b)
            g.restore()

    def latitude(self, h):
        radius = math.sqrt(max(0., 1 - h*h))
        return h * self.u, radius * self.horizontal, radius * self.depth

    def rim(self, circle, color, width, alpha, front=True):
        # At the projected limb, the camera-space depth changes sign.
        c, u, v = circle
        zc, zu, zv = np.stack(circle) @ self.camera[2]
        amp = math.hypot(zu, zv)
        if amp < 1e-6:
            return
        q = np.clip(-zc / amp, -1., 1.)
        pos, half = math.atan2(zv, zu), math.acos(q)
        a, b = (pos-half, pos+half) if front else (pos+half, pos-half+math.tau)
        if b - a > 1e-5:
            self.ellipse(c, u, v, a, b)
            self.ink(color, alpha)
            self.g.set_line_width(width)
            self.g.stroke()

    def globe(self):
        g = self.g
        x, y, r = self.cx, self.cy, self.r
        # Treat the unit ball as translucent so the interior stays visible.
        shadow = cairo.RadialGradient(0, 0, 0, 0, 0, 1)
        shadow.add_color_stop_rgba(0, *rgb(TEAL), .12)
        shadow.add_color_stop_rgba(1, *rgb(TEAL), 0.)
        g.save()
        g.translate(x, y + r + 37)
        g.scale(r * .83, 26)
        g.set_source(shadow)
        g.paint()
        g.restore()
        sphere = cairo.RadialGradient(x-r*.38, y-r*.58, 0, x, y, r)
        for s, color in [(0, "FFFFFA"), (.6, "EFF5EB"), (.955, "CCE2D8"), (1, "B4D5CB")]:
            sphere.add_color_stop_rgb(s, *rgb(color))
        g.set_source(sphere)
        g.arc(x, y, r, 0, math.tau)
        g.fill()
        circles = [self.latitude(math.sin(math.radians(a))) for a in range(-75, 76, 15)]
        for theta in np.arange(0, 180, 15):
            a = math.radians(theta + 7.5)
            equator = self.horizontal * math.cos(a) + self.depth * math.sin(a)
            circles.append((np.zeros(3), equator, self.u))
        for circle in circles:
            self.rim(circle, TEAL, .95, .15, False)
        for circle in circles:
            self.rim(circle, TEAL, 1.35, .41)
        g.arc(x, y, r, 0, math.tau)
        self.ink(TEAL)
        g.set_line_width(2.3)
        g.stroke()

    def cut(self):
        h, g = self.h, self.g
        if abs(h) > .99999:
            return
        circle = self.latitude(h)
        self.ellipse(*circle)
        self.ink("EB895F", .24)
        g.fill()
        self.rim(circle, CINNABAR, 2, .69, False)
        self.rim(circle, CINNABAR, 4.1, 1.)
        self.line(self.state, self.foot, CINNABAR, 3.5, 1., True)

    def pointer(self):
        # The solid arrow is the positive half of the unit test axis.
        g = self.g
        arrow = (self.pole-self.o)/np.linalg.norm(self.pole-self.o)
        normal = np.array([-arrow[1], arrow[0]])
        tip = self.pole - arrow * 8
        self.line(self.base, self.o, INK, 2.7, .8, True)
        self.line(self.o, tip - arrow * 15, INK, 4.1)
        g.move_to(*tip)
        g.line_to(*(tip-20*arrow+9*normal))
        g.line_to(*(tip-20*arrow-9*normal))
        g.close_path()
        self.ink(INK)
        g.fill()
        for p in (self.base, self.pole, self.o):
            self.dot(p, 7., PAPER)
            self.dot(p, 4.8, INK)
        self.dot(self.foot, 7., CINNABAR)
        y = self.o + arrow * (self.r+33)
        z = self.o - arrow * (self.r+33)
        if self.t < 39.5:
            self.text(y[0], y[1]+7, "YES", 23, INK, bold=True, align=.5, space=2, alpha=1-ease(self.t,39,39.5))
            self.text(z[0], z[1]+7, "NO", 23, INK, bold=True, align=.5, space=2, alpha=1-ease(self.t,39,39.5))
        else:
            self.text(y[0], y[1]+11, "u", 43, INK, MATH, italic=True, align=.5, alpha=ease(self.t,39.5,40))

    def marker(self):
        s = self.state
        self.line(self.o, s, CINNABAR, 4.8, ease(self.t, 20.8, 22.7))
        self.dot(s, 22, PAPER, .92)
        self.dot(s, 17.5, CINNABAR)
        self.dot(s, 7, PAPER)
        if self.t > 39.5:
            p = self.o + (self.r+40) * (s-self.o) / np.linalg.norm(s-self.o)
            self.text(p[0], p[1]+11, "v", 44, CINNABAR, MATH, italic=True, align=.5, alpha=ease(self.t,39.5,40))

    def angle(self):
        self.ellipse(np.zeros(3), .22 * self.u, .22 * self.horizontal, 0, math.pi/3)
        self.ink(INK)
        self.g.set_line_width(2.6)
        self.g.stroke()
        x, y = self.xyz(.36 * unit(30))
        self.text(x, y+7, "60°", 31, INK, SANS, bold=True, align=.5)

    def ruler(self):
        # During the exact side view these are true geometric distances.
        x, y, r = self.cx - self.r - 48, self.cy, self.r
        for h, label in zip((-1, -.5, 0, .5, 1), ("0","½","1","1½","2")):
            yy = y - h*r
            chosen = abs(self.h - h) < .00001
            color = CINNABAR if chosen else SLATE
            self.line((x-8, yy), (x+8, yy), color, 2)
            self.text(x-19, yy+10, label, 32, color, SANS, bold=chosen, align=1)
            if chosen or abs(h) == 1:
                xx = self.cx - math.sqrt(1-h*h)*r
                self.line((x+12, yy), (xx-12, yy), color, 1.8, .58, True)
        self.line((x,y-r),(x,y+r),SLATE,1.7)
        up = (1+self.h) * r * ease(self.t, 33.45, 34.8)
        self.line((x,y+r), (x,y+r-up), CINNABAR, 5.)
        self.dot((x,y+r-up),6.,CINNABAR)

    def compose(self):
        self.globe()
        self.opacity = track(self.t, [(0, .92), (4, .92), (5, 0), (15.1, 0), (16.7, 1),
                                     (50.5, 1), (52.2, 0)])
        if self.opacity > .001:
            self.cut()
        self.opacity = ease(self.t, 4.7, 5.7) - ease(self.t, 50.9, 52.1)
        if self.opacity > .001:
            self.pointer()
        self.opacity = ease(self.t, 27.6, 28.4) - ease(self.t, 38.2, 39.)
        if self.opacity > .001 and not self.poster:
            self.angle()
        self.opacity = ease(self.t,33.4,34.0) - ease(self.t,38.5,39)
        if self.opacity > .001:
            self.ruler()
        self.opacity = 1 - ease(self.t, 51, 52)
        self.marker()
        self.opacity = 1.
        self.copy()
        return self.page

    def scale(self):
        x0, x1, y = 90, 688, 693
        cx = x0 + (x1-x0)*self.p
        self.text(x0, y-46, "CHANCE OF YES", 22, SLATE, bold=True, space=2.6)
        self.text(x1, y-42, f"{self.p:.0%}", 68, CINNABAR, TITLE, align=1)
        for t in np.linspace(0, 1, 21):
            x = x0 + t * (x1-x0)
            self.line((x,y+13), (x,y+25 if round(20*t) % 5 == 0 else y+18),
                      SLATE, 1.6, .75)
        for t in (0, .5, 1):
            x = x0 + t * (x1-x0)
            self.text(x, y+59, f"{t:0.0%}", 26, SLATE, SANS, align=.5)
        self.line((x0,y), (x1,y), "BDD3CA", 7)
        self.line((x0,y), (cx,y), CINNABAR, 7)
        self.dot((cx,y), 13.3, PAPER)
        self.dot((cx,y), 10.7, CINNABAR)

    def copy(self):
        g = self.g
        t = self.t
        self.text(88, 62, "DISTINCTIONS", 23, TEAL, SANS, bold=True, space=4.5)
        self.text(1512, 62, "GEOMETRY OF A MEMORY", 21, SLATE, SANS, bold=True,
                  space=3.4, align=1)
        self.line((88, 88), (1512, 88), INK, 1.4, .58)
        self.line((88, 816), (1512, 816), INK, 1.4, .58)
        for t1, t2, index, title, body, formula in SCENES:
            if not t1 <= t < t2:
                continue
            if self.poster:
                index = "A ONE-MINUTE FILM"
                title = SCENES[0][3]
                body = "Every point on the orange disk\nhas the same chance of a yes."
                formula = ""
            on = 1 if not t1 else ease(t, t1, t1+.47)
            off = 0 if t2 == SECONDS else ease(t, t2-.38, t2)
            self.opacity = on - off
            g.save()
            g.translate(0, 12*(1-on) - 9*off)
            self.text(89, 183, index, 23, TEAL, bold=True, space=3)
            y = 289
            for s in title.split("\n"):
                self.text(83, y, s, 78, INK, TITLE, maxwidth=718)
                y += 84
            for s in body.split("\n"):
                self.text(88, y, s, 38, INK, SANS, maxwidth=677)
                y += 50
            if formula:
                self.text(87, y+43, formula, 54, TEAL, MATH, italic=True, maxwidth=677)
            g.restore()
        self.opacity = ease(t,4.8,5.7) - ease(t,51.1,52)
        if self.opacity > .001:
            self.scale()
        self.opacity = 1.
        self.text(88, 861, "What a World Must Remember", 27, SLATE, MATH, italic=True)
        self.text(1512, 861, "CHAPTERS  6  +  7", 20, SLATE, SANS, bold=True, align=1, space=2.8)


SCENES = [
    (0,5, "A YES-OR-NO TEST", "How often\nwill it say yes?",
     "The dot marks a memory state.\nIt can lie anywhere in the ball.", ""),
    (5,11.2, "01    CALIBRATION", "Pick two poles.",
     "Point the test up. The top pole\ngives a certain yes. The bottom\npole gives a certain no.", ""),
    (11.2,16.3, "02    MIXING", "Meet halfway.",
     "Pick a pole by tossing a fair coin.\nThat mix sits at the center.\nHalf the time, the test says yes.", ""),
    (16.3,22.2, "03    PROJECTION", "Go sideways.",
     "The test respects mixtures, so its\nslices of equal probability are flat.\nHere is the 50% slice.", ""),
    (22.2,27.4, "03    PROJECTION", "Climb the ball.",
     "All these slices are parallel.\nThe chance of a yes rises linearly\nwith height.", ""),
    (27.4,33.4, "04    A SIXTH OF A TURN", "Why 75%?",
     "At 60° from the axis, our point\non the surface sits halfway from\nthe equator to the top.", "cos 60° = ½"),
    (33.4,39.5, "04    A SIXTH OF A TURN", "Read the scale.",
     "The point is 1½ units above the\nbottom. The diameter is 2.\nTake their ratio.", "(1 + ½) / 2 = ¾"),
    (39.5,46.8, "05    A DIFFERENT TEST", "Tilt the axis.",
     "Keep the state v fixed. Turn\nthe test axis u away from it by\nanother 60°.", ""),
    (46.8,52, "06    THE RULE", "Any direction.",
     "For any state v, the dot product\nu · v measures its height along\nthe test’s unit axis u.",
     "P(yes) = (1 + u · v) / 2"),
    (52,60, "THE MEMORY THEOREM", "How many axes?",
     "In the book’s model, reversible\nregistration forces a ball.\n\nA residual trace and the spectator\ncondition narrow the choice to\na line segment or a ball with\nthree independent coordinates.", ""),
]


def render(seconds, width=WIDTH):
    return Plate(seconds, width).compose()


def check():
    """Exercise the camera and mathematical invariants without encoding video."""
    for t, expected in [(6.5, 1), (10.5, 0), (14, .5), (20, .5),
                        (30, .75), (36, .75), (46, .25), (49, .25)]:
        np.testing.assert_allclose(model(t)[3], expected, atol=1e-12)
    fixed = Plate(40, 160).state
    for frame in range(SECONDS * FPS):
        t = frame / FPS
        plate = Plate(t, 160)
        axis, state, height = plate.u, plate.v, plate.h
        np.testing.assert_allclose(np.dot(axis, state - height * axis), 0, atol=1e-12)
        if not 0 <= plate.p <= 1:
            raise ValueError(f"Out of range at {t} s")
        if 16.3 <= t <= 22.2:
            np.testing.assert_allclose(plate.p, .5, atol=1e-12)
        if 39.5 <= t <= 50.5:
            np.testing.assert_allclose(plate.state, fixed, atol=1e-12)
    for start, end, *_ in SCENES:
        render((start + end) / 2)
    print(f"Checked {SECONDS * FPS} model states and {len(SCENES)} layouts.")


def movie(out):
    if sys.byteorder != "little":
        raise SystemExit("Video encoding expects little-endian Cairo RGB24")
    command = [
        "ffmpeg", "-y", "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", "bgr0",
        "-s", f"{WIDTH}x{HEIGHT}", "-r", str(FPS), "-i", "pipe:0", "-an",
        "-c:v", "libx264", "-threads", "4", "-pix_fmt", "yuv420p",
        "-preset", "medium", "-crf", "22",
        "-vf", "scale=out_color_matrix=bt709", "-colorspace", "bt709",
        "-color_trc", "bt709", "-color_primaries", "bt709",
        "-movflags", "+faststart", "-map_metadata", "-1", str(out)]
    with subprocess.Popen(command, stdin=subprocess.PIPE) as proc:
        for i in range(SECONDS * FPS):
            frame = render(i/FPS)
            proc.stdin.write(frame.get_data())
        proc.stdin.close()
        if proc.wait():
            raise SystemExit("Video encoding failed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="test without writing files")
    parser.add_argument("--out", type=Path, default=HERE)
    parser.add_argument("--at", type=float, help="time in seconds for a single PNG")
    parser.add_argument("--width", type=int, default=1280, help="width of the still")
    args = parser.parse_args()
    if args.check:
        check()
        raise SystemExit
    if args.width <= 0 or args.width % 16:
        parser.error("Use a positive multiple of 16 for --width")
    if args.at is not None and not 0 <= args.at < SECONDS:
        parser.error("Frame time must lie in [0, 60)")
    args.out.mkdir(exist_ok=True, parents=True)
    if args.at is None:
        movie(args.out / "ball.mp4")
        image = Plate(30, args.width, poster=True).compose()
    else:
        image = render(args.at, args.width)
    image.write_to_png(str(args.out / "ball.png"))
