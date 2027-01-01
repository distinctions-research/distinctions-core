"""Exercise the offline notebook using Python Playwright and Chromium."""
import csv
import os
from pathlib import Path

from playwright.sync_api import sync_playwright

HERE = Path(__file__).resolve().parent


def exercise(page):
    def text(name):
        return page.locator(f"#{name}").inner_text()

    def set_value(name, value):
        page.locator(f"#{name}").evaluate(
            "(t,v) => {t.value=v; t.dispatchEvent(new Event('input'))}", value
        )

    for width in (320, 390, 768, 1300):
        page.set_viewport_size({"width": width, "height": 940})
        assert page.evaluate("document.documentElement.scrollWidth <= window.innerWidth")
        assert page.locator("header p").bounding_box()["width"] > 230
        if os.getenv("LAB_SHOTS"):
            shots = Path(os.environ["LAB_SHOTS"])
            page.screenshot(path=shots / f"w{width}.png", full_page=True)

    # Complementing all three white inputs preserves both reported parities.
    assert text("pattern").endswith("010")
    original = text("pair")
    page.locator("#other").click()
    assert text("pattern").endswith("101") and text("pair") == original
    for mask in range(8):
        bits = [(mask >> i) & 1 for i in range(3)]
        for i, bit in enumerate(bits):
            page.locator(f"#w{i}").set_checked(bool(bit))
        assert text("pattern").endswith("".join(map(str, bits)))
        job = "changes" if bits[0] ^ bits[1] else "holds"
        receipt = "changes" if bits[1] ^ bits[2] else "holds"
        assert text("pair").split() == ["Job", job, "·", "Receipt", receipt]

    assert "gap" in text("energy")
    set_value("pol", 180)
    assert "room" in text("energy")
    page.locator("#reset").click()
    assert "gap" in text("energy")
    assert [text(f"e{i}") for i in range(3)] == ["-0.200", "-0.010", "-0.020"]
    page.locator("#on").uncheck()
    assert text("e0") == "-0.280"
    set_value("rate", 85)
    assert "fails" in text("pass")

    with (HERE / "numeric" / "strip.csv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 9
    for row in rows:
        set_value("size", row["N"])
        set_value("ratio", f"{float(row['beta']):g}")
        assert text("cycles") == row["m"]
        for field, key in [("W3out", "white"), ("jointB", "over")]:
            assert abs(float(text(key)) - float(row[field])) < 5.1e-7


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    with sync_playwright() as pw:
        browser = pw.chromium.launch(executable_path=os.getenv("CHROMIUM"))
        try:
            page = browser.new_page(offline=True)
            errors = []
            page.on("pageerror", lambda e: errors.append(str(e)))
            page.goto((HERE / "Recursion_LXVIII.html").as_uri())
            exercise(page)
            assert not errors, errors
        finally:
            browser.close()
    print("Chromium offline lab passed four widths, eight change words, energy and rate controls, nine strip rows.")


if __name__ == "__main__":
    main()
