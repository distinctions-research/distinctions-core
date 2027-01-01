module

public import Distinctions.Observer.TransferDecision
public import Distinctions.Observer.TransferRotation

@[expose] public section

/-!
# Comparing the two experiments on the same unitary

The first apparatus sees the carrier alone. The second starts with
a Bell pair, lets the carrier pass through the collision and decoder
and tests the original Bell vector. The reference stays untouched.
-/

noncomputable section
namespace Distinctions.Observer.Transfer

open Matrix Finset
open scoped Kronecker

variable {I J L : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Fintype L]

def pair (I : Type) [Fintype I] [DecidableEq I] : I × I → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt (Fintype.card I) : ℂ))⁻¹ else 0

def overlap (T : Box I) := star (pair I) ⬝ᵥ ((T ⊗ₖ (1 : Box I)) *ᵥ pair I)

omit [Nonempty I] in
theorem overlap_eq (T : Box I) : overlap T = T.trace / (Fintype.card I : ℂ) := by
  have hc : (Real.sqrt (Fintype.card I) : ℂ)^2 = (Fintype.card I : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ) ≤ Fintype.card I)
  simp [overlap,dotProduct,mulVec,pair,Fintype.sum_prod_type,one_apply,ite_mul,mul_ite,
    apply_ite (starRingEnd ℂ)]
  rw [trace,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [diag_apply]
  conv_rhs => rw [←hc,div_eq_mul_inv,←inv_pow]
  ring

theorem normalized : star (pair I) ⬝ᵥ pair I = 1 := by
  have h := overlap_eq (1 : Box I)
  have hp : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa only [overlap,one_kronecker_one,one_mulVec,trace_one,div_self hp] using h

def retest (A : J → Box I) (B : L → Box I) :=
  ∑ u : J × L, ‖overlap (B u.2 * A u.1)‖^2

omit [Nonempty I] in
theorem retest_eq (A : J → Box I) (B : L → Box I) :
    retest A B = score A B / (Fintype.card I : ℝ)^2 := by
  simp only [retest,score,overlap_eq,norm_div,Complex.norm_natCast,div_pow,Finset.sum_div]

omit [Nonempty I] in
theorem experiment (A D : J → Box I) (B : L → Box I) :
    (retest A B + retest D B)/2 = bell A D B := by
  rw [retest_eq,retest_eq,bell]
  ring

theorem perfect {U : Box (Bool × I)} (hu : Uᴴ * U = 1)
    {P : Box I} (hp : Test P) {B : L → Box I} (hb : Complete B)
    (hs : success (blocks U false) (blocks U true) P = 1) :
    Even (Fintype.card I) ∧
    (retest (blocks U false) B + retest (blocks U true) B)/2 ≤ 1/4 := by
  constructor
  · by_contra hn
    have he := odd_miss hu hp (Nat.not_even_iff_odd.mp hn)
    have hm : 0 < 1 / (2 * Fintype.card I : ℝ) := by positivity
    unfold success at hs
    linarith
  rw [experiment]
  apply (upper hu hp hb).trans
  norm_num [frontier,hs]

/-- The maximum is over every finite carrier, every binary test and
every finite Kraus decoder. It is attained on a single carrier qubit. -/
theorem optimum (p : ℝ) (hl : 1/2 ≤ p) (hr : p ≤ 1) :
    IsGreatest {q : ℝ | ∃ (I L : Type) (_ : Fintype I) (_ : DecidableEq I)
        (_ : Nonempty I) (_ : Fintype L) (U : Box (Bool × I)) (P : Box I) (B : L → Box I),
      Uᴴ * U = 1 ∧ Test P ∧ Complete B ∧
      success (blocks U false) (blocks U true) P ≥ p ∧
      (retest (blocks U false) B + retest (blocks U true) B)/2 = q} (frontier p) := by
  constructor
  · obtain ⟨U,hu,_,hp,hb,hm,hf⟩ := Rotation.boundary p hl hr
    refine ⟨Bool, Unit,inferInstance,inferInstance,inferInstance,inferInstance,
      U,Rotation.guess false,Rotation.decoder,hu,test_of_sharp hp,hb,?_,?_⟩
    · rw [success,hm]; linarith
    · rw [experiment]; exact hf
  · rintro q ⟨I,L,_,_,_,_,U,P,B,hu,hp,hb,hg,rfl⟩
    rw [experiment]
    apply (upper hu hp hb).trans
    unfold frontier
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add le_rfl (Real.sqrt_le_sqrt (by linarith))

end Distinctions.Observer.Transfer
