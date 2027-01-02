module

public import Std

@[expose] public section

/-!
Six weighted pair channels. Coordinates are integers. The vacuum and each mark
below are twice the corresponding unit vector, so a compressed matrix entry
is computed with an extra factor of four. No division or normalization of
the six weights is used. The identities also hold for signed weights.
-/

namespace Channels

inductive Pair where
  | p12 | p13 | p14 | p23 | p24 | p34

open Pair

structure Weights where
  a : Int  -- 12
  b : Int  -- 13
  c : Int  -- 14
  d : Int  -- 23
  e : Int  -- 24
  f : Int  -- 34

structure Vec where
  x : Int
  y : Int
  z : Int
  t : Int

def dot (r s : Vec) := r.x*s.x + r.y*s.y + r.z*s.z + r.t*s.t
def scale (a : Int) (r : Vec) : Vec := ⟨a*r.x,a*r.y,a*r.z,a*r.t⟩
def add (r s : Vec) : Vec := ⟨r.x+s.x,r.y+s.y,r.z+s.z,r.t+s.t⟩

def vacuum : Vec := ⟨1,1,1,1⟩
def mark : Pair → Vec
  | p12 => ⟨1,1,-1,-1⟩
  | p13 => ⟨1,-1,1,-1⟩
  | p14 => ⟨1,-1,-1,1⟩
  | p23 => ⟨-1,1,1,-1⟩
  | p24 => ⟨-1,1,-1,1⟩
  | p34 => ⟨-1,-1,1,1⟩

def opp : Pair → Pair
  | p12 => p34
  | p13 => p24
  | p14 => p23
  | p23 => p14
  | p24 => p13
  | p34 => p12

def pick (k : Weights) : Pair → Int
  | p12 => k.a
  | p13 => k.b
  | p14 => k.c
  | p23 => k.d
  | p24 => k.e
  | p34 => k.f

def E (k : Weights) := k.a + k.b + k.c + k.d + k.e + k.f
def q (k : Weights) (p : Pair) := pick k p - pick k (opp p)
def v (k : Weights) (p : Pair) := E k - pick k p - pick k (opp p)

/-- F on the third letter in a signed program. The two affected letters
exchange with the program sign s. The other two pass untouched. -/
def move (s : Int) (r : Vec) : Pair → Vec
  | p12 => ⟨s*r.y,s*r.x,r.z,r.t⟩
  | p13 => ⟨s*r.z,r.y,s*r.x,r.t⟩
  | p14 => ⟨s*r.t,r.y,r.z,s*r.x⟩
  | p23 => ⟨r.x,s*r.z,s*r.y,r.t⟩
  | p24 => ⟨r.x,s*r.t,r.z,s*r.y⟩
  | p34 => ⟨r.x,r.y,s*r.t,s*r.z⟩

def combined (k : Weights) (s : Int) (r : Vec) : Vec :=
  let u := move s r
  add (add (scale k.a (u p12)) (scale k.b (u p13)))
    (add (add (scale k.c (u p14)) (scale k.d (u p23)))
         (add (scale k.e (u p24)) (scale k.f (u p34))))

/-- (I−F minus) − (I−F plus) = F plus − F minus. -/
def response (k : Weights) (r : Vec) : Vec :=
  add (combined k 1 r) (scale (-1) (combined k (-1) r))

def matrix (k : Weights) (r : Vec) : Vec :=
  ⟨2*(k.a*r.y+k.b*r.z+k.c*r.t), 2*(k.a*r.x+k.d*r.z+k.e*r.t),
   2*(k.b*r.x+k.d*r.y+k.f*r.t), 2*(k.c*r.x+k.e*r.y+k.f*r.z)⟩

theorem offDiagonal (k : Weights) (r : Vec) : response k r = matrix k r := by
  simp only [response,combined,move,scale,add,matrix,Vec.mk.injEq]
  exact ⟨by grind, by grind, by grind, by grind⟩

/-- The compression in a vacuum and one mark is E I + q X − 2 v N.
This does not assert that the plane is invariant. -/
theorem projected (k : Weights) (p : Pair) :
    dot vacuum (response k vacuum) = 4 * E k ∧
    dot (mark p) (response k vacuum) = 4 * q k p ∧
    dot vacuum (response k (mark p)) = 4 * q k p ∧
    dot (mark p) (response k (mark p)) = 4 * (E k - 2*v k p) := by
  rw [offDiagonal, offDiagonal]
  cases p <;> simp only [dot,vacuum,mark,matrix,q,v,E,pick,opp] <;> grind

def sumSix (f : Pair → Int) :=
  f p12 + f p13 + f p14 + f p23 + f p24 + f p34

theorem average (k : Weights) :
    sumSix (q k) = 0 ∧ sumSix (v k) = 4 * E k := by
  simp only [sumSix,q,v,pick,opp,E]
  grind

/-- All three independent mark components of the emitted state. -/
theorem emission (k : Weights) :
    response k vacuum =
      add (scale (E k) vacuum)
        (add (scale (q k p12) (mark p12))
          (add (scale (q k p13) (mark p13)) (scale (q k p14) (mark p14)))) := by
  rw [offDiagonal]
  simp only [add,scale,q,pick,opp,E,mark,matrix,vacuum,Vec.mk.injEq]
  grind

theorem noMarks (k : Weights) :
    response k vacuum = scale (E k) vacuum ↔
      q k p12 = 0 ∧ q k p13 = 0 ∧ q k p14 = 0 := by
  rw [emission]
  simp only [scale,add,vacuum,mark,Vec.mk.injEq]
  omega

#print axioms offDiagonal
#print axioms projected
#print axioms average
#print axioms emission
#print axioms noMarks

end Channels
