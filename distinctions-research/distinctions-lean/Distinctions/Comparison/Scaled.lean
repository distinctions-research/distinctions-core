module

public import Distinctions.Comparison.Profiles
public import Distinctions.Comparison.Moments

@[expose] public section

/-!
# Finite Gram systems up to a change of scale

Instead of averaging a metric on vectors we integrate products of the
coordinate functionals on the norm ball. The weights therefore multiply
columns. For each selected pulse, invariance identifies the corresponding
column with a column of this matrix of second moments.
-/

noncomputable section
namespace Distinctions.Comparison
open MeasureTheory Module

variable {G ι : Type*} [Group G] {f : G → ℝ} {m : G}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Real positive semidefiniteness, including symmetry and all signed
linear combinations, with no restriction on the cardinality of the list. -/
structure Positive [Fintype ι] (K : ι → ι → ℝ) : Prop where
  symm : ∀ i j, K i j = K j i
  test : ∀ a : ι → ℝ, 0 ≤ ∑ i, ∑ j, a i * a j * K i j

namespace Moments
variable [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure]
  [Fintype ι] (l : ι → W →ₗ[ℝ] ℝ) (a : ι → ℝ)

theorem combination (r : W →ₗ[ℝ] ℝ) :
    moment μ (∑ i, a i • l i) r = ∑ i, a i * moment μ (l i) r := by
  unfold moment
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum _ (fun i _ => (integrable μ (l i) r 0 1).const_mul (a i))]
  simp only [integral_const_mul]

theorem positive : Positive (fun i j => moment μ (l i) (l j)) := by
  refine ⟨fun _ _ => swap μ _ _,?_⟩
  intro x
  let z : W →ₗ[ℝ] ℝ := ∑ i, x i • l i
  have hn : 0 ≤ moment μ z z := integral_nonneg (fun _ => mul_self_nonneg _)
  rw [show moment μ z z = ∑ i, x i * moment μ (l i) z from combination μ l x z] at hn
  apply hn.trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [swap,show moment μ z (l i) = _ from combination μ l x (l i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [swap μ (l j) (l i),mul_assoc]

end Moments

variable [Fintype ι] {g : ι → G}

/-- At a chosen radius s, the distortion bound depends only on the
number of labels, even if those labels are linearly dependent. -/
theorem Frame.scaled (A : Frame f g W) (hd : finrank ℝ W ≤ Fintype.card ι)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ (d : ι → ℝ) (b : ℝ), 0 < b ∧
      (∀ i, (1-s)^2 * s^(Fintype.card ι) * b ≤ d i ∧ d i ≤ b) ∧
      Positive (fun i j => kernel f g i j * d j) := by
  letI : ProperSpace W := FiniteDimensional.proper ℝ W
  letI : MeasurableSpace W := borel W
  haveI : BorelSpace W := ⟨rfl⟩
  let μ : Measure W := Measure.addHaar
  let d (i : ι) := Moments.moment μ (A.coord i) (A.coord i)
  refine ⟨d,Moments.mass μ,Moments.mass_pos μ,?_,?_⟩
  · intro i
    refine ⟨?_,Moments.upper μ (A.coord i) (A.bound i)⟩
    have hp := pow_le_pow_of_le_one hs.le hs'.le hd
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
      (Moments.mass_pos μ).le).trans
      (Moments.lower μ (A.coord i) (A.vector i) (A.unit i) (A.calibrate i) hs hs')
  · have he : (fun i j => kernel f g i j * d j) =
        (fun i j => Moments.moment μ (A.coord i) (A.coord j)) := by
      funext i j
      symm
      apply Moments.project μ _ _ (A.pulse j) (A.invol j) (A.isometry j)
      · intro x
        rw [A.reflects,map_sub,map_smul,A.entry,smul_eq_mul]
        ring
      · intro x
        rw [A.reflects,map_sub,map_smul,A.calibrate,smul_eq_mul]
        ring
    rw [he]
    exact Moments.positive μ A.coord

theorem Replacement.scaled (h : Replacement f m) (g : ι → G)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ (d : ι → ℝ) (b : ℝ), 0 < b ∧
      (∀ i, (1-s)^2 * s^(Fintype.card ι) * b ≤ d i ∧ d i ≤ b) ∧
      Positive (fun i j => kernel f g i j * d j) := by
  obtain ⟨W,_,_,_,hd,⟨A⟩⟩ := h.frame g
  exact A.scaled hd hs hs'

end Distinctions.Comparison
