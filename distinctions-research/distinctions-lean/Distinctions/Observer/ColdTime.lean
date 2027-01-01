module

public import Distinctions.Core.FiniteProbInfo
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The time required for a finite spectral correlation to drop

The law describes energy increments, which can have either sign. Its
first two moments are inputs from the Hamiltonian. The real correlation
is one minus the drop. No monotonicity of this correlation is needed.
-/

noncomputable section
namespace Distinctions.Observer.ColdTime

open Real Distinctions.FiniteProbInfo

theorem sin_lower (x : ℝ) : x - x^2/2 ≤ sin x := by
  rcases le_total x 0 with hx | hx
  · have h := Real.abs_sin_le_abs (x := x)
    rw [abs_of_nonpos hx] at h
    linarith [neg_abs_le (sin x), sq_nonneg x]
  let f (t : ℝ) := sin t - t + t^2/2
  have dh (t : ℝ) : HasDerivAt f (cos t - 1 + t) t := by
    convert (((hasDerivAt_sin t).sub (hasDerivAt_id' t)).add
      (((hasDerivAt_id' t).pow 2).div_const 2)) using 1
    ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => cos t - 1 + t)
      (convex_Ici _) (fun t _ => (dh t).continuousAt.continuousWithinAt)
      (fun t _ => (dh t).hasDerivWithinAt) ?_
    intro t ht
    change 0 ≤ cos t - 1 + t
    have hn : 0 ≤ t := interior_subset ht
    rcases le_total t 2 with h | h
    · linarith [Real.one_sub_sq_div_two_le_cos (x := t), mul_nonneg hn (sub_nonneg.mpr h)]
    · linarith [Real.neg_one_le_cos t]
  have h := hm (Set.left_mem_Ici) hx hx
  simp [f] at h
  linarith

/-- A supporting line for the real loss in terms of the imaginary part. -/
theorem support (x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    d * (x - x^2/2) - d^2/2 ≤ 1 - cos x := by
  linarith only [mul_le_mul_of_nonneg_left (sin_lower x) hd, sin_sq_add_cos_sq x,
    sq_nonneg (d - sin x), sq_nonneg (1 - cos x)]

variable {Ω : Type*} [Fintype Ω] (P : Law Ω) (X : Ω → ℝ)

def drop (t : ℝ) : ℝ := P.mean (fun i => 1 - cos (t * X i))

theorem even (t : ℝ) : drop P X (-t) = drop P X t := by
  simp [drop, neg_mul]

theorem upper (t : ℝ) :
    drop P X t ≤ t^2/2 * P.mean (fun i => X i ^ 2) := by
  rw [← Law.mean_scale]
  unfold drop Law.mean
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg i)
  linarith only [Real.one_sub_sq_div_two_le_cos (x := t*X i)]

theorem lower (t : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    d * (t * P.mean X - t^2/2 * P.mean (fun i => X i ^ 2)) - d^2/2 ≤ drop P X t := by
  have h : P.mean (fun i => d * (t * X i - t^2/2 * X i^2) - d^2/2) ≤ drop P X t := by
    unfold drop Law.mean
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg i)
    linarith only [support (t*X i) hd]
  rw [Law.mean_sub, Law.mean_const, Law.mean_scale, Law.mean_sub,
    Law.mean_scale, Law.mean_scale] at h
  exact h

/-- The two bounds hold throughout an explicit interval of scaled time. -/
theorem window {a b R c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h₁ : a ≤ R^2 * P.mean X)
    (h₂ : (R^2)^2 * P.mean (fun i => X i ^ 2) ≤ b) (hs : c*b ≤ a) :
    (a*c)^2/8 ≤ drop P X (c*R^2) ∧ drop P X (c*R^2) ≤ c^2*b/2 := by
  have hm := mul_le_mul_of_nonneg_left h₂ (sq_nonneg c)
  have hh : c*a/2 ≤ c*R^2 * P.mean X - (c*R^2)^2/2 * P.mean (fun i => X i^2) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hc, hm, mul_le_mul_of_nonneg_left hs hc]
  have hd : 0 ≤ a*c/2 := by positivity
  constructor
  · linarith only [lower P X (c*R^2) hd, mul_le_mul_of_nonneg_left hh hd]
  · linarith only [upper P X (c*R^2), hm]

theorem continuous_drop : Continuous (drop P X) := by
  unfold drop Law.mean
  exact continuous_finset_sum _ fun i _ =>
    continuous_const.mul (continuous_const.sub (continuous_cos.comp
      (continuous_id.mul continuous_const)))

/-- The first time at which the real loss reaches a chosen positive
threshold is between constant multiples of R². The lower bound is
squared to avoid choosing any convention for square roots. -/
theorem first_hit {a b R c δ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h₁ : a ≤ R^2 * P.mean X)
    (h₂ : (R^2)^2 * P.mean (fun i => X i ^ 2) ≤ b) (hs : c*b ≤ a)
    (hd : 0 < δ) (hδ : δ ≤ (a*c)^2/8) :
    ∃ t, IsLeast {t : ℝ | 0 ≤ t ∧ δ ≤ drop P X t} t ∧
      0 < t ∧ 2*δ*(R^2)^2 ≤ b*t^2 ∧ t ≤ c*R^2 := by
  let S := Set.Icc 0 (c*R^2) ∩ {t | δ ≤ drop P X t}
  have hS : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_drop P X))
  have hne : S.Nonempty :=
    ⟨c*R^2, ⟨by positivity, le_rfl⟩, hδ.trans (window P X ha hc h₁ h₂ hs).1⟩
  obtain ⟨t, ⟨⟨ht,ht'⟩,hd'⟩,hl⟩ := hS.exists_isLeast hne
  change δ ≤ drop P X t at hd'
  refine ⟨t, ⟨⟨ht,hd'⟩, ?_⟩, ?_, ?_, ht'⟩
  · rintro s ⟨hs₀,hs₁⟩
    rcases le_total s (c*R^2) with h | h
    · exact hl ⟨⟨hs₀,h⟩,hs₁⟩
    · exact ht'.trans h
  · exact lt_of_le_of_ne ht fun he => by
      rw [← he] at hd'
      linarith only [hd,hd',upper P X 0]
  · linarith only [mul_le_mul_of_nonneg_left (hd'.trans (upper P X t)) (sq_nonneg (R^2)),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg t)]

end Distinctions.Observer.ColdTime
