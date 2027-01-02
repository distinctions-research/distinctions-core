module

public import Std

@[expose] public section

namespace Distinctions.C22
variable {V : Type}

-- Rational finite mass accounting. A list entry represents one of L
-- disjoint reporting arcs, with at most D units of total program mass.
def total : List V → (V → Rat) → Rat
  | [], _ => 0
  | i::is, f => f i + total is f

theorem total_constant (is : List V) (c : Rat) :
    total is (fun _ => c) = (is.length : Rat) * c := by
  induction is with
  | nil => simp [total]
  | cons i is ih => rw [total,ih,List.length_cons]; grind

theorem total_add (is : List V) (f g : V → Rat) :
    total is (fun i => f i + g i) = total is f + total is g := by
  induction is with
  | nil => simp [total]; grind
  | cons i is ih => simp only [total,ih]; grind

theorem total_sub (is : List V) (f g : V → Rat) :
    total is (fun i => f i - g i) = total is f - total is g := by
  induction is with
  | nil => simp [total]; grind
  | cons i is ih => simp only [total,ih]; grind

theorem total_mul (is : List V) (f : V → Rat) (c : Rat) :
    total is (fun i => c * f i) = c * total is f := by
  induction is with
  | nil => simp [total]
  | cons i is ih => simp only [total,ih]; grind

theorem total_mono (is : List V) (f g : V → Rat)
    (h : ∀ i ∈ is, f i ≤ g i) : total is f ≤ total is g := by
  induction is with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [total]
    grind

theorem square_nonneg (x : Rat) : 0 ≤ x^2 := by
  rw [show x^2 = x*x by grind]
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg h h
    grind

theorem tangent (x L : Rat) : (2*L)*x - 1 ≤ (L*L)*x^2 := by
  have h := square_nonneg (L*x-1)
  grind

theorem total_tangent (is : List V) (f : V → Rat) (L : Rat) :
    (2*L)*total is f - is.length ≤ (L*L)*total is (fun i => (f i)^2) := by
  have h := total_mono is (fun i => (2*L)*f i - 1)
    (fun i => (L*L)*(f i)^2) (fun i _ => tangent _ _)
  rw [total_sub,total_mul,total_constant,total_mul] at h
  simpa using h

-- At least one full unit of report probability lies outside the
-- correct arcs when L ≥ D+1. Even after squaring, ≥ 1/L remains.
theorem packing (is : List V) (w : V → Rat) (D : Nat)
    (many : D < is.length) (cap : total is w ≤ (D : Rat)) :
    1 ≤ (is.length : Rat) * total is (fun i => (1-w i)^2) := by
  let L := (is.length : Rat)
  have pos : 0 < L := by
    have h := Rat.natCast_lt_natCast.mpr (show 0 < is.length by omega)
    simpa [L] using h
  have miss : 1 ≤ total is (fun i => 1-w i) := by
    rw [total_sub,total_constant]
    have h := Rat.natCast_le_natCast.mpr (show D + 1 ≤ is.length by omega)
    rw [Rat.natCast_add] at h
    grind
  have k := Rat.mul_le_mul_of_nonneg_left miss (show 0 ≤ 2*L by grind)
  have g := total_tangent is (fun i => 1-w i) L
  apply Rat.le_of_mul_le_mul_left _ pos
  unfold L at *
  grind

-- b is a common lower bound on the loss coefficient, including a
-- hypothetical positive survival floor and the minimum arc separation.
theorem meeting_loss (is : List V) (w now next : V → Rat)
    (D : Nat) (b : Rat) (hb : 0 < b) (many : D < is.length)
    (cap : total is w ≤ (D : Rat))
    (loss : ∀ i ∈ is, b*(1-w i)^2 ≤ now i - next i) :
    b ≤ (is.length : Rat)*(total is now - total is next) := by
  have len : (0 : Rat) ≤ is.length := by
    simpa using Rat.natCast_le_natCast.mpr (Nat.zero_le is.length)
  have h := Rat.mul_le_mul_of_nonneg_left (packing is w D many cap)
    (show 0 ≤ b by grind)
  have g := total_mono is (fun i => b*(1-w i)^2) (fun i => now i-next i) loss
  rw [total_mul,total_sub] at g
  have u := Rat.mul_le_mul_of_nonneg_left g len
  grind

theorem cumulative (is : List V) (w s : Nat → V → Rat)
    (D : Nat) (b : Rat) (hb : 0 < b) (many : D < is.length)
    (cap : ∀ t, total is (w t) ≤ (D : Rat))
    (loss : ∀ t i, i ∈ is → b*(1-w t i)^2 ≤ s t i - s (t+1) i)
    (k : Nat) :
    (k : Rat)*b ≤ (is.length : Rat)*(total is (s 0)-total is (s k)) := by
  induction k with
  | zero => grind
  | succ k ih =>
    have step := meeting_loss is (w k) (s k) (s (k+1)) D b hb many (cap k) (loss k)
    rw [Rat.natCast_add]
    grind

theorem finite_limit (is : List V) (w s : Nat → V → Rat)
    (D : Nat) (b : Rat) (hb : 0 < b) (many : D < is.length)
    (cap : ∀ t, total is (w t) ≤ (D : Rat))
    (loss : ∀ t i, i ∈ is → b*(1-w t i)^2 ≤ s t i - s (t+1) i)
    (bounds : ∀ t i, i ∈ is → 0 ≤ s t i ∧ s t i ≤ 1)
    (k : Nat) : (k : Rat)*b ≤ (is.length : Rat)^2 := by
  have top := total_mono is (s 0) (fun _ => 1) (fun i hi => (bounds 0 i hi).2)
  have bot := total_mono is (fun _ => 0) (s k) (fun i hi => (bounds k i hi).1)
  rw [total_constant] at top bot
  have len : (0 : Rat) ≤ is.length := by
    simpa using Rat.natCast_le_natCast.mpr (Nat.zero_le is.length)
  have h := Rat.mul_le_mul_of_nonneg_left
    (show total is (s 0)-total is (s k) ≤ (is.length : Rat) by grind) len
  have g := cumulative is w s D b hb many cap loss k
  grind

theorem long_enough (b ceiling : Rat) (hb : 0 < b) :
    ∃ k : Nat, ceiling < (k : Rat)*b := by
  let u := (ceiling/b).floor + 1
  have h := Rat.lt_floor_add_one (ceiling/b)
  have l := Rat.intCast_le_intCast.mpr (show u ≤ (u.toNat : Int) by omega)
  rw [Rat.intCast_natCast] at l
  apply Exists.intro u.toNat
  apply (Rat.div_lt_iff hb).mp
  unfold u at *
  grind

theorem capacity (is : List V) (w s : Nat → V → Rat)
    (D : Nat) (b : Rat) (hb : 0 < b)
    (cap : ∀ t, total is (w t) ≤ (D : Rat))
    (loss : ∀ t i, i ∈ is → b*(1-w t i)^2 ≤ s t i - s (t+1) i)
    (bounds : ∀ t i, i ∈ is → 0 ≤ s t i ∧ s t i ≤ 1) :
    is.length ≤ D := by
  by_cases h : D < is.length
  · obtain ⟨k,hk⟩ := long_enough b ((is.length : Rat)^2) hb
    have bad := finite_limit is w s D b hb h cap loss bounds k
    grind
  · omega

-- The same local processor at every translate in one spatial dimension.
-- A third coordinate would leave a further free difference.
def homogeneous {P A : Type} (f : Int → Int → P → A) :=
  ∀ x y z p, f (x+z) (y+z) p = f x y p

theorem relative {P A : Type} (f : Int → Int → P → A) (h : homogeneous f)
    (x y : Int) (p : P) : f x y p = f 0 (y-x) p := by
  have g := h x y (-x) p
  rw [show x+ -x=0 by omega,show y+ -x=y-x by omega] at g
  exact g.symm

theorem collision {P A : Type} (f : Int → Int → P → A) (h : homogeneous f)
    (x : Int) (p : P) : f x x p = f 0 0 p := by
  rw [relative f h x x,Int.sub_self]

-- An independent check of the fair-sign moments used for fresh copies.
def walk : Nat → Rat → (Rat → Rat) → Rat
  | 0, x, f => f x
  | n+1, x, f => (walk n (x+1) f + walk n (x-1) f)/2

theorem second (n : Nat) (x : Rat) :
    walk n x (fun z => z^2) = x^2 + n := by
  induction n generalizing x with
  | zero => rw [walk]; grind
  | succ n ih => rw [walk,ih,ih,Rat.natCast_add]; grind

theorem fourth (n : Nat) (x : Rat) :
    walk n x (fun z => z^4) = x^4+6*n*x^2+3*(n:Rat)^2-2*n := by
  induction n generalizing x with
  | zero => rw [walk]; grind
  | succ n ih => rw [walk,ih,ih,Rat.natCast_add]; grind

theorem spin_numerator (n : Nat) :
    4*(n:Rat)^2 + 4*n*walk n 0 (fun z => z^2) + walk n 0 (fun z => z^4)
      = 11*(n:Rat)^2 - 2*n := by
  rw [second,fourth]
  grind


-- Exact combinatorics of the four-position construction in Moving.tex.
def gap (a b c d : Int) : Int × Int := (a+b-c-d,c-d)

theorem translate_gap (a b c d z : Int) :
    gap (a+z) (b+z) (c+z) (d+z) = gap a b c d := by
  simp only [gap, Prod.mk.injEq]
  omega

theorem exchange_gap (a b c d : Int) : gap b a c d = gap a b c d := by
  unfold gap
  rw [Int.add_comm b a]

theorem gap_step (a b c d i j k l : Int) :
    gap (a+i) (b+j) (c+k) (d+l) =
      ((gap a b c d).1 + (gap i j k l).1,
       (gap a b c d).2 + (gap i j k l).2) := by
  simp only [gap, Prod.mk.injEq]
  omega

theorem arbitrary_at_meeting (x y : Int) (h : (x+y)%2 = 0) :
    ∃ a c d : Int, gap a a c d = (x,y) := by
  refine ⟨(x+y)/2,y,0,?_⟩
  simp only [gap, Prod.mk.injEq]
  omega

-- Choose just the first representative of each coincident location.
def crowded (a b c d : Int) : Nat :=
  (if a = b ∨ a = c ∨ a = d then 1 else 0) +
  (if b ≠ a ∧ (b = c ∨ b = d) then 1 else 0) +
  (if c ≠ a ∧ c ≠ b ∧ c = d then 1 else 0)

def pairEvents (a b c d : Int) : Nat :=
  (if a = b then 1 else 0) + (if a = c then 1 else 0) +
  (if a = d then 1 else 0) + (if b = c then 1 else 0) +
  (if b = d then 1 else 0) + (if c = d then 1 else 0)

theorem crowd_upper (a b c d : Int) : crowded a b c d ≤ 2 := by
  unfold crowded
  grind

theorem crowd_cover (a b c d : Int) : crowded a b c d ≤ pairEvents a b c d := by
  unfold crowded pairEvents
  grind

theorem crowd_pair (a c d : Int) : 1 ≤ crowded a a c d := by
  unfold crowded
  grind

theorem gap_mean (x y : Rat) :
    x/2 + x/2 - y/2 - (-y)/2 = x ∧ y/2 - (-y)/2 = y := by grind

def variance (x : Rat) := 1/2 - x^2/4

theorem gap_variance (x y : Rat) (hw : x^2 + y^2 = 1) :
    2*variance x + 2*variance y + 2*variance (-y) ≤ 5/2 := by
  unfold variance
  have := square_nonneg y
  grind

theorem group_error (x y u v : Rat) :
    (x+u)^2 + (y+v)^2 ≤ 2*((x^2+y^2)+(u^2+v^2)) := by
  have a := square_nonneg (x-u)
  have b := square_nonneg (y-v)
  grind

theorem meeting_lattice (x y : Int) :
    (∃ a c d : Int, gap a a c d = (x,y)) ↔ (x+y)%2 = 0 := by
  constructor
  · rintro ⟨a,c,d,h⟩
    simp only [gap,Prod.mk.injEq] at h
    omega
  · exact arbitrary_at_meeting x y

#print axioms total_constant
#print axioms total_add
#print axioms total_sub
#print axioms total_mul
#print axioms total_mono
#print axioms square_nonneg
#print axioms tangent
#print axioms total_tangent
#print axioms packing
#print axioms meeting_loss
#print axioms cumulative
#print axioms finite_limit
#print axioms long_enough
#print axioms capacity
#print axioms relative
#print axioms collision
#print axioms second
#print axioms fourth
#print axioms spin_numerator
#print axioms translate_gap
#print axioms exchange_gap
#print axioms gap_step
#print axioms arbitrary_at_meeting
#print axioms crowd_upper
#print axioms crowd_cover
#print axioms crowd_pair
#print axioms gap_mean
#print axioms gap_variance
#print axioms group_error
#print axioms meeting_lattice
end Distinctions.C22
