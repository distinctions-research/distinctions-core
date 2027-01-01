module

public import Distinctions.Radiation.Patch
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-!
# Exclusion by a silent experiment

Use the nonnegative Lebesgue integral so that infinite fees cannot be
mistaken for zero. No countability or absolute continuity of the outer
spectrum is required. A classification of the possible sectors and the
connection of physical fees to their kernels are separate inputs.
-/
noncomputable section
namespace Distinctions.Radiation
open MeasureTheory
open scoped ENNReal

/-- For the massive sector the two components are those of a pure
transverse scalar in the +--- convention. This implication is weaker than
requiring that the entire tensor be a pure transverse scalar. -/
def Invisible (s : Sector) (m : ℝ) (k : Space) (J : Tensor) : Prop :=
  match s with
  | .scalar => trace J = 0
  | .massive => ∃ c : ℂ, energy J = -(lenSq k:ℂ)*c ∧ trace J = (3:ℂ)*m^2*c

theorem invisible_zero {s : Sector} {p b m : ℝ} {k : Space}
    (h : Invisible s m k (experiment p b m k)) : detector s p b m k = 0 := by
  cases s
  · exact h
  · obtain ⟨c,he,ht⟩ := h
    simp only [detector,he,ht]
    ring

theorem orbit_nonzero {p b : ℝ} (hp : 0 < p) (hs : p^2 < 1) (hb : 0 < b)
    (s : Sector) (m : ℝ) (ν : Measure Space) [ν.IsOpenPosMeasure]
    {fee : Space → ℝ≥0∞} (hf : AEMeasurable fee ν)
    (hk : ∀ᵐ k ∂ν, fee k = 0 → Invisible s m k (experiment p b m k)) :
    (∫⁻ k, fee k ∂ν) ≠ 0 := by
  intro hz
  have hall : detector s p b m =ᵐ[ν] 0 := by
    filter_upwards [hk,(lintegral_eq_zero_iff' hf).mp hz] with k h hzero
    exact invisible_zero (h hzero)
  have h := ((continuous_detector s p b m).ae_eq_iff_eq ν continuous_const).mp hall
  obtain ⟨k,hk'⟩ := (patch s m hp hs hb).2
  exact hk' (congrFun h k)

/-- The index may carry species, mass, multiplicity and any mixture of
the two tested sectors. The total need only dominate this contribution.
Massless helicities are deliberately outside this index. -/
theorem silence {ι : Type*} [MeasurableSpace ι] {p b : ℝ}
    (hp : 0 < p) (hs : p^2 < 1) (hb : 0 < b)
    (s : ι → Sector) (mass : ι → ℝ) (μ : Measure ι) (ν : ι → Measure Space)
    [∀ i, (ν i).IsOpenPosMeasure] (fee : ι → Space → ℝ≥0∞)
    (hf : ∀ᵐ i ∂μ, AEMeasurable (fee i) (ν i))
    (ho : AEMeasurable (fun i => ∫⁻ k, fee i k ∂(ν i)) μ)
    (hk : ∀ᵐ i ∂μ, ∀ᵐ k ∂(ν i), fee i k = 0 →
      Invisible (s i) (mass i) k (experiment p b (mass i) k))
    {total : ℝ≥0∞} (hpaid : (∫⁻ i, ∫⁻ k, fee i k ∂(ν i) ∂μ) ≤ total)
    (quiet : total = 0) : μ = 0 := by
  have hz := (lintegral_eq_zero_iff' ho).mp (le_zero_iff.mp (hpaid.trans_eq quiet))
  have h : ∀ᵐ _i ∂μ, False := by
    filter_upwards [hf,hk,hz] with i hfi hki hzi
    exact orbit_nonzero hp hs hb (s i) (mass i) (ν i) hfi hki hzi
  simpa [ae_iff,Measure.measure_univ_eq_zero] using h

end Distinctions.Radiation
