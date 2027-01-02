module

public import Std

@[expose] public section

/-!
# Direct finite-distribution argument for the signed hot pair

An atom can serve many signed labels at the second endpoint. Its two costs
there include the positive and negative active masses separately.
-/
namespace ReturnHome.Marginals
open Lean.Grind Std
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

structure Outcome (R : Type) where
  q : R -- outcome probability at zero
  r : R -- outcome probability at the other age
  plus : R -- weight of positive active correction in r
  minus : R
  a : R -- real coordinate of the correction
  b : R -- imaginary coordinate
  variation : R -- absolute difference between q and r, or any upper bound

def Valid (x : Outcome R) : Prop :=
  0 ≤ x.q ∧ 0 ≤ x.plus ∧ 0 ≤ x.minus ∧ x.plus + x.minus ≤ x.r ∧
  x.a^2 + x.b^2 ≤ 1 ∧ x.q-x.r ≤ x.variation ∧ x.r-x.q ≤ x.variation

def live (x : Outcome R) := x.plus + x.minus
def fee₀ (x : Outcome R) := x.q*(2 - 2*x.a)
def fee₁ (s : R) (x : Outcome R) := x.plus*(2+x.a-s*x.b) + x.minus*(2+x.a+s*x.b)

/-- Four times the total conditional loss at one outcome, dropping
the nonnegative idle part of the second cost. -/
theorem local_fee (x : Outcome R) (s : R) (hs : s^2 = 3) (hx : Valid x) :
    2 * live x - (x.variation+x.r-x.q) ≤ (fee₀ x+fee₁ s x) := by
  obtain ⟨hq,hp,hm,hl,hu,hv,hw⟩ := hx
  have hp1 : x.a+s*x.b ≤ 2 := by
    have a := OrderedRing.sq_nonneg (a := 2*x.a-1)
    have b := OrderedRing.sq_nonneg (a := 2*x.b-s)
    grind
  have hm1 : x.a-s*x.b ≤ 2 := by
    have a := OrderedRing.sq_nonneg (a := 2*x.a-1)
    have b := OrderedRing.sq_nonneg (a := 2*x.b+s)
    grind
  have hp2 : 0 ≤ 2+x.a-s*x.b := by
    have a := OrderedRing.sq_nonneg (a := 2*x.a+1)
    have b := OrderedRing.sq_nonneg (a := 2*x.b-s)
    grind
  have hm2 : 0 ≤ 2+x.a+s*x.b := by
    have a := OrderedRing.sq_nonneg (a := 2*x.a+1)
    have b := OrderedRing.sq_nonneg (a := 2*x.b+s)
    grind
  have ha : 0 ≤ 2-2*x.a := by
    have a := OrderedRing.sq_nonneg (a := x.a-1)
    have b := OrderedRing.sq_nonneg (a := x.b)
    grind
  have p := OrderedRing.mul_le_mul_of_nonneg_left hp1 hp
  have m := OrderedRing.mul_le_mul_of_nonneg_left hm1 hm
  unfold live fee₀ fee₁
  by_cases jq : x.plus + x.minus ≤ x.q
  · have h := OrderedRing.mul_le_mul_of_nonneg_right jq ha
    grind
  · have q : x.q ≤ x.plus + x.minus := by grind
    by_cases small : 0 ≤ x.a
    · have h := OrderedRing.mul_le_mul_of_nonneg_right q small
      grind
    · have n : x.a ≤ 0 := by grind
      have h := OrderedRing.mul_le_mul_of_nonneg_left n hq
      have p' := OrderedRing.mul_nonneg hp hp2
      have m' := OrderedRing.mul_nonneg hm hm2
      grind

def total (g : Outcome R → R) : List (Outcome R) → R
  | [] => 0
  | x::xs => g x + total g xs

theorem marginal_fee (xs : List (Outcome R)) (s : R) (hs : s^2 = 3)
    (ok : ∀ x ∈ xs, Valid x) :
    2 * total live xs -
      (total Outcome.variation xs + total Outcome.r xs - total Outcome.q xs)
      ≤ (total fee₀ xs+total (fee₁ s) xs) := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih =>
    have h := local_fee x s hs (ok x (by simp))
    have ht := ih (by intro y hy; exact ok y (by simp [hy]))
    simp only [total]
    grind

theorem tv_floor (xs : List (Outcome R)) (s p d e f : R) (hs : s^2 = 3)
    (ok : ∀ x ∈ xs, Valid x)
    (same_total : total Outcome.q xs = total Outcome.r xs)
    (tv : total Outcome.variation xs ≤ 2*d)
    (active : p ≤ total live xs)
    (left : total fee₀ xs ≤ 4*e) (right : total (fee₁ s) xs ≤ 4*f) :
    p-d ≤ 2*(e+f) ∧ (p-d ≤ 4*e ∨ p-d ≤ 4*f) := by
  have h := marginal_fee xs s hs ok
  grind


/-- u=(p-d)/2 per unresolved sign, v=d/2 per revealed sign, w=1-p idle.
h=1/2 and k=s/2 describe the half-angle correction. -/
def witness (u v w h k : R) : List (Outcome R) :=
  [ ⟨w+2*v, w, 0, 0, 1, 0, 2*v⟩,
    ⟨u, u, u, 0, h, k, 0⟩,
    ⟨u, u, 0, u, h, -k, 0⟩,
    ⟨0, v, v, 0, -h, k, v⟩,
    ⟨0, v, 0, v, -h, -k, v⟩ ]

omit [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [LT R] [LE R] in
theorem exact_mass (u v w h k : R) (n : w+2*u+2*v=1) :
    total Outcome.q (witness u v w h k) = 1 ∧
    total Outcome.r (witness u v w h k) = 1 ∧
    total live (witness u v w h k) = 2*u + 2*v ∧
    total Outcome.variation (witness u v w h k) = 4*v := by
  simp only [witness,total,live]
  grind

theorem exact_fee (u v w h k s : R)
    (hs : s^2=3) (hh : 2*h=1) (hk : 2*k=s) :
    total fee₀ (witness u v w h k) = 2*u ∧
    total (fee₁ s) (witness u v w h k) = 2*u := by
  have hsk : 2*(s*k) = 3 := by grind
  simp only [witness,total,fee₀,fee₁]
  grind

theorem valid_witness (u v w h k s : R)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : s^2=3) (hh : 2*h=1) (hk : 2*k=s) :
    ∀ x ∈ witness u v w h k, Valid x := by
  have hunit : h^2+k^2 = 1 := by grind
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false]
  intro x hx
  rcases hx with h₀|h₁|h₂|h₃|h₄ <;> subst x <;> unfold Valid <;> grind

#print axioms local_fee
#print axioms marginal_fee
#print axioms tv_floor
#print axioms exact_mass
#print axioms exact_fee
#print axioms valid_witness
end ReturnHome.Marginals
