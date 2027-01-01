module

public import Distinctions.Flight.Windows
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Uniform stability of the four-size decoder
On every compact set of closed projections the same error constant works,
including at frequencies orthogonal to one or several legs.
-/
noncomputable section
namespace Distinctions.Flight
open Finset
open scoped ComplexConjugate

theorem continuous_ray (b : ℝ) : Continuous (ray b) := by
  let c : ℂ := b * (2*Real.pi*Complex.I)
  let F (z : ℂ) := 1 - Complex.exp (z*c)
  have h : HasDerivAt F (-c) 0 := by
    simpa [F] using ((((hasDerivAt_id' (0:ℂ)).mul_const c).cexp).const_sub 1)
  have he : ray b = (Function.update (fun z => (F z - F 0) / (z - 0)) 0 (-c)) ∘
      Complex.ofReal := by
    funext x
    by_cases hx : x = 0
    · simp [hx,ray,c]
    simp [ray,hx,Function.update_of_ne (Complex.ofReal_ne_zero.mpr hx),F,c,factor,mul_assoc,
      mul_left_comm,mul_comm]
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [he]
    refine ContinuousAt.comp ?_ Complex.continuous_ofReal.continuousAt
    rw [Complex.ofReal_zero]
    exact h.continuousAt_div
  have h' : ContinuousAt (fun y : ℝ => factor (b*y) / (y:ℂ)) x := by
    exact ContinuousAt.div (by unfold factor; fun_prop) Complex.continuous_ofReal.continuousAt
      (Complex.ofReal_ne_zero.mpr hx)
  apply h'.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact if_neg hy

def weights (t : Legs) (j : Fin 4) := transfer t (size base j)
def power (w : Fin 4 → ℂ) := ∑ j, ‖w j‖^2

theorem power_pos (t : Legs) (hc : Closed t) : 0 < power (weights t) := by
  obtain ⟨i,hi⟩ := transfer_nonzero t hc
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,pow_pos (norm_pos_iff.mpr hi) _⟩

theorem decoder_error (w d : Fin 4 → ℂ) (hw : ∃ j, w j ≠ 0) (f : ℂ) :
    ‖decode w d - f‖ ≤ (∑ i, ‖w i‖ * ‖d i - w i * f‖) / power w := by
  have he : decode w d - f = decode w (fun i => d i - w i * f) := by
    conv => lhs; rhs; rw [← decode_exact w hw f]
    simp only [decode, mul_sub, sum_sub_distrib, sub_div]
  rw [he, decode, norm_div, Complex.norm_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))]
  apply div_le_div_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
  exact norm_sum_le_of_le _ (fun i _ => by simp [norm_mul])

theorem stable_on_compact {K : Set Legs} (hk : IsCompact K) (hne : K.Nonempty)
    (hc : ∀ t ∈ K, Closed t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ (d : Fin 4 → ℂ) (f : ℂ) (ε : ℝ),
      0 ≤ ε → (∀ i, ‖d i - weights t i * f‖ ≤ ε) → ‖decode (weights t) d - f‖ ≤ C*ε := by
  let ratio (t : Legs) := (∑ i, ‖weights t i‖) / power (weights t)
  have hw (j : Fin 4) : Continuous (fun t => weights t j) :=
    by
      unfold weights transfer
      exact continuous_finset_prod _ (fun i _ => (continuous_ray (size base j)).comp (continuous_apply i))
  have hh : ContinuousOn ratio K := by
    exact (continuous_finset_sum _ (fun i _ => (hw i).norm)).continuousOn.div
      (continuous_finset_sum _ (fun i _ => (hw i).norm.pow 2)).continuousOn
      (fun t ht => (power_pos _ (hc t ht)).ne')
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn hne hh
  refine ⟨max 1 (ratio x),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro t ht d f ε hε hd
  apply (decoder_error _ d (transfer_nonzero _ (hc t ht)) f).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ((hm ht).trans (le_max_right _ _)) hε)
  unfold ratio
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hd i) (norm_nonneg _)) (power_pos t (hc t ht)).le

end Distinctions.Flight
