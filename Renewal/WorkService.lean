module

public import Std

@[expose] public section

/-!
Local arithmetic of a ring contact. The six directed edges a,b,x,y,c,d
run from vertex i-3 to vertex i+3. The common endpoint of x,y is i.
true is R (1), false is L (0). Heights and increments are integers.
-/

namespace Service

def cost (p : Bool) : Int := if p then -1 else 1

/-- A symmetric bound on an integer difference. -/
abbrev near (x y d : Int) : Prop := x ≤ y + d ∧ y ≤ x + d

theorem near_iff_abs (x y d : Int) :
    near x y d ↔ ((x - y).natAbs : Int) ≤ d := by
  unfold near
  omega

/-- The window guard for the forward contact. -/
abbrev forward (a b x y c d : Bool) : Prop :=
  x = true ∧ y = false ∧ (a = true ∨ b = true) ∧ (c = false ∨ d = false)

abbrev mixed (x y z : Bool) : Prop := ¬ (x = y ∧ y = z)

abbrev legal (a b x y c d : Bool) : Prop :=
  mixed a b x ∧ mixed b x y ∧ mixed x y c ∧ mixed y c d

set_option synthInstance.maxSize 1024 in
/-- The active pair and legality of every affected triple characterize the test. -/
theorem forward_iff_legal_after :
    ∀ a b x y c d : Bool, forward a b x y c d ↔
      x = true ∧ y = false ∧ legal a b false true c d := by
  intro a b
  cases a <;> cases b <;> decide

theorem forward_no_triples (a b x y c d : Bool)
    (ok : forward a b x y c d) : legal a b false true c d :=
  ((forward_iff_legal_after a b x y c d).mp ok).2.2

/-- The old word must also have been legal to allow the reverse contact. -/
theorem reverse_on_legal_input :
    ∀ a b x y c d : Bool, legal a b x y c d → forward a b x y c d →
      (a = false ∨ b = false) ∧ (c = true ∨ d = true) := by
  intro a b
  cases a <;> cases b <;> decide

/-- A three-edge height difference has magnitude one exactly for mixed triples. -/
theorem mixed_iff_bounded_cost :
    ∀ a b c : Bool, mixed a b c ↔ near (cost a + cost b + cost c) 0 1 := by
  intro a b
  cases a <;> cases b <;> decide

/-- Six consecutive differences in a lift of the file. -/
def slopes (a b x y c d : Bool) (l3 l2 l1 h r1 r2 r3 : Int) : Prop :=
  l2 - l3 = cost a ∧ l1 - l2 = cost b ∧ h - l1 = cost x ∧
  r1 - h = cost y ∧ r2 - r1 = cost c ∧ r3 - r2 = cost d

theorem window_iff_four_bounds
    (a b x y c d : Bool) (l3 l2 l1 h r1 r2 r3 : Int)
    (hs : slopes a b x y c d l3 l2 l1 h r1 r2 r3) :
    legal a b x y c d ↔
      near l3 h 1 ∧ near l2 r1 1 ∧ near l1 r2 1 ∧ near h r3 1 := by
  unfold legal
  simp only [mixed_iff_bounded_cost]
  unfold slopes at hs
  unfold near
  omega

theorem forward_iff_costs :
    ∀ a b x y c d : Bool, forward a b x y c d ↔
      cost x < 0 ∧ 0 < cost y ∧
      cost a + cost b + cost x < 0 ∧ 0 < cost y + cost c + cost d := by
  intro a b
  cases a <;> cases b <;> decide

theorem forward_iff_strict_min
    (a b x y c d : Bool) (l3 l2 l1 h r1 r2 r3 : Int)
    (hs : slopes a b x y c d l3 l2 l1 h r1 r2 r3) :
    forward a b x y c d ↔ h < l1 ∧ h < r1 ∧ h < l3 ∧ h < r3 := by
  rw [forward_iff_costs]
  unfold slopes at hs
  omega

/-- Changing 10 to 01 adds two at i and leaves all other heights untouched. -/
theorem exchange_raises_center
    (a b c d : Bool) (l3 l2 l1 h r1 r2 r3 : Int) :
    slopes a b true false c d l3 l2 l1 h r1 r2 r3 ↔
    slopes a b false true c d l3 l2 l1 (h + 2) r1 r2 r3 := by
  unfold slopes
  simp only [cost, Bool.false_eq_true, ite_true, ite_false]
  omega

/-- Lipschitz initial and final profiles control signed crossing counts. -/
theorem count_bound (x y ci cj d : Int)
    (h0 : near x y d) (h1 : near (x + 2 * ci) (y + 2 * cj) d) :
    near ci cj d := by
  unfold near at *
  omega

/-- Since the old lower bound still holds, only the upper one can fail. -/
theorem raise_iff_upper (x y w : Int) (h : near x y w) :
    near (x + 2) y w ↔ x + 2 ≤ y + w := by
  unfold near at *
  omega

theorem lower_iff_lower (x y w : Int) (h : near x y w) :
    near (x - 2) y w ↔ y ≤ x - 2 + w := by
  unfold near at *
  omega

theorem raise_unit_iff_strict (x y : Int) (h : near x y 1) :
    near (x + 2) y 1 ↔ x < y := by
  unfold near at *
  omega

/-- On a tight descent, the target's deficit cannot shrink. -/
theorem tight_deficit (x y tx ty w : Int)
    (tight : x = y + w) (target : near tx ty w) :
    tx - x ≤ ty - y := by
  unfold near at target
  omega

theorem tight_forces_deficient (x y tx ty w : Int)
    (tight : x = y + w) (target : near tx ty w) (need : x + 2 ≤ tx) :
    y + 2 ≤ ty := by
  have := tight_deficit x y tx ty w tight target
  omega

/-- At unit width any blocked raise descends to another deficient site. -/
theorem blocked_unit_descends (x y tx ty : Int)
    (current : near x y 1) (target : near tx ty 1)
    (need : x + 2 ≤ tx) (blocked : ¬ near (x + 2) y 1)
    (distinct : x ≠ y) :
    y < x ∧ y + 2 ≤ ty := by
  unfold near at *
  omega

/-- The dual propagation statement for lowering toward a target. -/
theorem tight_forces_excess (x y tx ty w : Int)
    (tight : y = x + w) (target : near tx ty w) (need : tx + 2 ≤ x) :
    ty + 2 ≤ y := by
  unfold near at target
  omega

/-- The only gap to change on an exchange is the middle gap. -/
def patch (l m r : Bool) : Bool := Bool.xor (Bool.xor l m) r

abbrev swaps (l m r newM : Bool) : Prop :=
  Bool.xor l newM = Bool.xor m r ∧ Bool.xor newM r = Bool.xor l m

theorem patch_swaps : ∀ l m r : Bool, swaps l m r (patch l m r) := by
  decide

theorem patch_unique :
    ∀ l m r newM : Bool, swaps l m r newM ↔ newM = patch l m r := by
  decide

theorem patch_inverse :
    ∀ l m r : Bool, patch l (patch l m r) r = m := by
  decide

theorem patch_fixed_iff :
    ∀ l m r : Bool, patch l m r = m ↔ Bool.xor l m = Bool.xor m r := by
  decide

/-- A growing sweep carries exactly the parity of the passed comparisons. -/
theorem patch_transport :
    ∀ l m r : Bool,
      patch l m r = Bool.xor (Bool.xor m (Bool.xor l m)) (Bool.xor m r) := by
  decide


end Service
