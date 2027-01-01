module

public import Distinctions.Observer.PartnerChangeLayout

@[expose] public section

/-!
# Restoration of a fair binary selector

Both conditional outputs must remain in place. The only adjustable
parameter is one relative phase. Projecting the selector back onto its
initial state leaves the pointwise average of the two branch amplitudes.
-/

noncomputable section
namespace Distinctions.Observer.PartnerChange

open Finset
open scoped ComplexConjugate

namespace Alternatives

def Normalized (p : Alternatives) : Prop :=
  (∑ i, ‖p.old i‖^2) = 1 ∧ (∑ i, ‖p.fresh i‖^2) = 1

def fidelity (p : Alternatives) (z : ℂ) : ℝ :=
  ∑ i, ‖(p.old i + z*p.fresh i)/2‖^2

private theorem pointwise (u v z : ℂ) (hz : ‖z‖ = 1) :
    4 * ‖(u + z*v)/2‖^2 = ‖u‖^2 + ‖v‖^2 + 2*(z*(star u * v)).re := by
  have he : ‖u + z*v‖^2 = ‖u‖^2 + ‖z*v‖^2 + 2*(z*(star u * v)).re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  rw [norm_mul,hz,one_mul] at he
  rw [norm_div,div_pow,he]
  norm_num
  ring

theorem gain (p : Alternatives) (h : p.Normalized) {z : ℂ} (hz : ‖z‖ = 1) :
    2 * p.fidelity z - 1 = (z * p.inner).re := by
  have he : 4*p.fidelity z = 1 + 1 + 2*(z*p.inner).re := by
    unfold fidelity
    rw [Finset.mul_sum]
    simp_rw [pointwise _ _ z hz,Finset.sum_add_distrib]
    rw [h.1,h.2]
    simp only [inner,Finset.mul_sum,Complex.re_sum]
  linarith

private theorem phase (x : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ (z*x).re = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨1,by simp,by simp [hx]⟩
  have hne := norm_ne_zero_iff.mpr hx
  refine ⟨conj x / (‖x‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
        div_self hne]
  · have h : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hne
    rw [div_mul_eq_mul_div,← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
      Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ h,Complex.ofReal_re]

theorem best_phase (p : Alternatives) (h : p.Normalized) :
    IsGreatest {g : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ g = 2*p.fidelity z - 1} ‖p.inner‖ := by
  constructor
  · obtain ⟨z,hz,he⟩ := phase p.inner
    exact ⟨z,hz,by rw [p.gain h hz,he]⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [p.gain h hz]
    exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans_eq
      (by rw [norm_mul,hz,one_mul])

end Alternatives
end Distinctions.Observer.PartnerChange
