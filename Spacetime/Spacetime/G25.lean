module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-! Additive alternatives, dark permutations and the replacement identity. -/
@[expose] public section
namespace G25
open Finset

variable {α V : Type*}

def D [Add V] (F G : α → V) (a b : α) : V := F a + G b
def U [Add V] (F G : α → V) (a : α) : V := D F G a a

section Dark
variable [AddCommGroup V] {F G : α → V} {p : α → α}
variable (h : ∀ a, D F G a (p a) = 0)

include h in
theorem difference (a : α) : U F G a = G a - G (p a) := by
  have f : F a = -G (p a) := eq_neg_of_add_eq_zero_left (h a)
  unfold U D
  rw [f, add_comm, sub_eq_add_neg]

include h in
theorem along (a : α) (n : ℕ) :
    ∑ i ∈ range n, U F G (p^[i] a) = G a - G (p^[n] a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, difference h, Function.iterate_succ_apply']
    abel

include h in
theorem cycle (a : α) (n : ℕ) (ha : p^[n] a = a) :
    ∑ i ∈ range n, U F G (p^[i] a) = 0 := by
  rw [along h, ha, sub_self]

include h in
theorem fixed (a : α) (ha : p a = a) : U F G a = 0 := by
  rw [difference h, ha, sub_self]

include h in
theorem opposite (a b : α) (h₁ : p a = b) (h₂ : p b = a) :
    U F G a = -U F G b := by
  rw [difference h, difference h, h₁, h₂, neg_sub]

include h in
theorem triangle (a b c : α) (h₁ : p a = b) (h₂ : p b = c) (h₃ : p c = a) :
    U F G a + U F G b + U F G c = 0 := by
  simp only [difference h, h₁, h₂, h₃]
  abel

theorem full_sum [Fintype α] (π : Equiv.Perm α)
    (zero : ∀ a, D F G a (π a) = 0) :
    ∑ a, U F G a = 0 := by
  simp only [difference (p := π) zero, sum_sub_distrib]
  rw [Equiv.sum_comp π G, sub_self]
end Dark

section Scalar
variable [Fintype α] [Nonempty α]

noncomputable def mean (f : α → ℝ) := (∑ a, f a) / (Fintype.card α : ℝ)
noncomputable def variance (f : α → ℝ) := mean fun a => (f a - mean f)^2

omit [Nonempty α] in
lemma mean_add (f g : α → ℝ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  simp [mean, sum_add_distrib, add_div]

omit [Nonempty α] in
lemma mean_sub (f g : α → ℝ) :
    mean (fun a => f a - g a) = mean f - mean g := by
  simp [mean, sum_sub_distrib, sub_div]

lemma mean_const (r : ℝ) : mean (fun _ : α => r) = r := by
  have h : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [mean, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ h]

omit [Nonempty α] in
lemma mean_mul (r : ℝ) (f : α → ℝ) :
    mean (fun a => r * f a) = r * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

lemma variance_formula (f : α → ℝ) :
    variance f = mean (fun a => (f a)^2) - (mean f)^2 := by
  have e : (fun a => (f a - mean f)^2) =
      (fun a => (f a)^2 - (2*mean f)*f a + (mean f)^2) := by
    funext a
    ring
  unfold variance
  rw [e, mean_add, mean_sub, mean_mul, mean_const]
  ring

theorem independent_moment (F G : α → ℝ) :
    mean (fun a => mean fun b => (D F G a b)^2) =
      mean (fun a => (F a)^2) + mean (fun a => (G a)^2) + 2*mean G*mean F := by
  have e (a : α) : mean (fun b => (D F G a b)^2) =
      (F a)^2 + mean (fun b => (G b)^2) + 2*mean G*F a := by
    simp only [D, add_sq']
    rw [mean_add, mean_add, mean_const, mean_mul]
    ring
  simp only [e]
  rw [mean_add, mean_add, mean_const, mean_mul]

theorem replacement_identity (F G : α → ℝ) :
    2 * mean (fun a => mean fun b => (D F G a b)^2) =
      mean (fun a => (U F G a)^2) + (mean (U F G))^2 +
        variance (fun a => F a - G a) := by
  have e : mean (fun a => (U F G a)^2) + mean (fun a => (F a - G a)^2) =
      2 * mean (fun a => (F a)^2) + 2 * mean (fun a => (G a)^2) := by
    rw [← mean_add, ← mean_mul, ← mean_mul, ← mean_add]
    congr 1
    funext a
    unfold U D
    ring
  have m : mean (U F G) = mean F + mean G := mean_add F G
  rw [independent_moment, variance_formula, mean_sub, m]
  rw [← sub_eq_of_eq_add' (Eq.symm e)]
  ring

omit [Nonempty α] in
theorem variance_nonneg (f : α → ℝ) : 0 ≤ variance f := by
  unfold variance mean
  exact div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem replacement_bound (F G : α → ℝ) :
    mean (fun a => (U F G a)^2) ≤
      2 * mean (fun a => mean fun b => (D F G a b)^2) := by
  rw [replacement_identity]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (variance_nonneg _))

theorem variance_vanishes (f : α → ℝ) :
    variance f = 0 ↔ ∀ a, f a = mean f := by
  have h : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (∑ a, (f a - mean f)^2) / (Fintype.card α : ℝ) = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left h,
    Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg _)]
  simp [sub_eq_zero]

theorem replacement_equality (F G : α → ℝ) :
    2 * mean (fun a => mean fun b => (D F G a b)^2) =
      mean (fun a => (U F G a)^2) ↔
    mean (U F G) = 0 ∧ ∀ a, F a - G a = mean (fun b => F b - G b) := by
  rw [replacement_identity, add_assoc, add_eq_left,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (variance_nonneg _), variance_vanishes]
  simp

end Scalar
#print axioms difference
#print axioms along
#print axioms cycle
#print axioms fixed
#print axioms opposite
#print axioms triangle
#print axioms full_sum
#print axioms variance_formula
#print axioms independent_moment
#print axioms replacement_identity
#print axioms variance_nonneg
#print axioms replacement_bound
#print axioms variance_vanishes
#print axioms replacement_equality
end G25
