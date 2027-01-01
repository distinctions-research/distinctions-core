module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The scalar comparison in a single traversal

A sesquilinear readout of a bypass amplitude plus a routed amplitude
has at most one harmonic. Calibration at the identity and nonnegativity
fix its phase. A second traversal can violate the conclusion.
-/
noncomputable section
namespace Distinctions.Return

def OneUse (d : ℂ → ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ z : ℂ, ‖z‖ = 1 → d z = a + b * z.re + c * z.im

theorem oneUse_of_amp {E : Type*} [AddCommGroup E] [Module ℂ E]
    (q : E →ₛₗ[starRingEnd ℂ] E →ₗ[ℂ] ℂ) (x y : E) :
    OneUse (fun z => (q (x + z • y) (x + z • y)).re) := by
  refine ⟨(q x x).re + (q y y).re, (q x y).re + (q y x).re,
    (q y x).im - (q x y).im, fun z hz => ?_⟩
  have h : (starRingEnd ℂ) z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply,
    map_smul, smul_eq_mul]
  rw [mul_add, RingHom.id_apply, ← mul_assoc z ((starRingEnd ℂ) z), mul_comm z ((starRingEnd ℂ) z),
    h, one_mul]
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem OneUse.calibrate {d : ℂ → ℝ} (h : OneUse d) (he : d 1 = 0)
    (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ d z) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ z : ℂ, ‖z‖ = 1 → d z = k * (1 - z.re) := by
  obtain ⟨a,b,c,h⟩ := h
  have hab : a + b = 0 := by simpa [he] using (h 1 (norm_one)).symm
  have ha := hn (-1) (by simp)
  rw [h _ (by simp)] at ha
  simp at ha
  have hm : IsLocalMin (fun t => a + b * Real.cos t + c * Real.sin t) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    let z : ℂ := ⟨Real.cos t,Real.sin t⟩
    have hz : ‖z‖ = 1 := by
      have hnz : ‖z‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        dsimp [z]
        nlinarith [Real.sin_sq_add_cos_sq t]
      nlinarith [norm_nonneg z]
    have hv := hn z hz
    rw [h _ hz] at hv
    simpa [hab] using hv
  have hd := hm.hasDerivAt_eq_zero (((Real.hasDerivAt_cos 0).const_mul b).const_add a
    |>.add ((Real.hasDerivAt_sin 0).const_mul c))
  simp at hd
  refine ⟨a, by linarith, fun z hz => ?_⟩
  rw [h z hz, hd, show b = -a by linarith]
  ring

/-- An ordinary scalar channel has no phase reference. -/
theorem no_reference {d : ℂ → ℝ} (he : d 1 = 0)
    (h : ∀ z : ℂ, ‖z‖ = 1 → d z = d 1) :
    ∀ z : ℂ, ‖z‖ = 1 → d z = 0 := fun z hz => (h z hz).trans he

theorem second_harmonic : ¬ OneUse (fun z => 1 - (z * z).re) := by
  rintro ⟨a,b,c,h⟩
  have w := h 1 (by simp)
  have x := h (-1) (by simp)
  have y := h Complex.I (by simp)
  have z := h (-Complex.I) (by simp)
  simp at w x y z
  linarith

end Distinctions.Return
