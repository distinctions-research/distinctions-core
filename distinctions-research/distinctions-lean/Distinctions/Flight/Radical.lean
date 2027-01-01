module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A four-size phase code

The fourth root is only used through its fourth power. The proof uses
the parity of the exponent of two in an integer square and two applications
of a quadratic norm. No algebraic independence hypothesis is required.
-/
noncomputable section
namespace Distinctions.Flight

private theorem square_two (a b : ℤ) (h : (a:ℝ)^2 = 2 * (b:ℝ)^2) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · simp [hb] at h
    exact ⟨h,hb⟩
  have he : a ^ 2 = 2 * b ^ 2 := by exact_mod_cast h
  have ha := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at ha
  change a.natAbs ^ 2 = 2 * b.natAbs ^ 2 at ha
  have hval := congrArg (fun n : ℕ => n.factorization 2) ha
  have hb' : b.natAbs ≠ 0 := by omega
  simp only [Nat.factorization_mul (by norm_num : (2:ℕ) ≠ 0) (pow_ne_zero 2 hb'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization_self] at hval
  omega

private theorem linear_two {r : ℝ} (hr : r^2 = 2) (a b : ℤ)
    (h : (a:ℝ) + b*r = 0) : a = 0 ∧ b = 0 := by
  apply square_two
  rw [show (a:ℝ) = -(b*r) by linarith, neg_sq, mul_pow, hr, mul_comm]

theorem radical_four {s : ℝ} (hs : s^4 = 2) (a b c d : ℤ)
    (h : (a:ℝ) + b*s + c*s^2 + d*s^3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hr : (s^2)^2 = 2 := by rw [← pow_mul]; exact hs
  have h₁ : ((a:ℝ)+c*s^2)^2 = s^2*((b:ℝ)+d*s^2)^2 := by
    rw [← mul_pow, show (a:ℝ)+c*s^2 = -(s*((b:ℝ)+d*s^2)) by linear_combination h, neg_sq]
  have h₂ : (((a^2+2*c^2-4*b*d : ℤ):ℝ)) + ((2*a*c-b^2-2*d^2 : ℤ):ℝ)*s^2 = 0 := by
    push_cast
    linear_combination h₁ + (-c^2+2*b*d+d^2*s^2)*hs
  obtain ⟨u,v⟩ := linear_two hr _ _ h₂
  have u' : (a:ℝ)^2+2*c^2-4*b*d = 0 := by exact_mod_cast u
  have v' : 2*(a:ℝ)*c-b^2-2*d^2 = 0 := by exact_mod_cast v
  have z : ((a:ℝ)^2-2*c^2)^2 + 2*((b:ℝ)^2-2*d^2)^2 = 0 := by
    linear_combination (a^2+2*c^2+4*b*d)*u' - 2*(2*a*c+b^2+2*d^2)*v'
  have hac := square_two a c (by nlinarith [sq_nonneg ((b:ℝ)^2-2*d^2)])
  have hbd := square_two b d (by nlinarith [sq_nonneg ((a:ℝ)^2-2*c^2)])
  exact ⟨hac.1,hbd.1,hac.2,hbd.2⟩

theorem powers_independent {s : ℝ} (hs : s^4 = 2) (n : Fin 4 → ℤ)
    (h : ∑ j, (n j:ℝ)*s^j.val = 0) : ∀ j, n j = 0 := by
  simp [Fin.sum_univ_four] at h
  obtain ⟨a,b,c,d⟩ := radical_four hs (n 0) (n 1) (n 2) (n 3) h
  intro j
  fin_cases j <;> assumption

theorem different_legs {s : ℝ} (hs : s^4 = 2) {i j : Fin 4}
    {a b : ℤ} (ha : a ≠ 0) (he : (a:ℝ)*s^i.val = (b:ℝ)*s^j.val) : i = j := by
  by_contra hij
  let n : Fin 4 → ℤ := fun k => (if k = i then a else 0) - (if k = j then b else 0)
  have hn : ∑ k, (n k:ℝ)*s^k.val = 0 := by
    simp [n,sub_mul,ite_mul,Finset.sum_sub_distrib,he]
  have hi := powers_independent hs n hn i
  simp [n,hij,ha] at hi

end Distinctions.Flight
