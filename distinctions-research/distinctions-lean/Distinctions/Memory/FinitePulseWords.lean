module

public import Distinctions.Memory.Reciprocity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Recovering the word expansion from one- and two-slot experiments

What a Memory Must Do §§30–31. Each finite word has a smooth response
to independent choices of its time parameters. Nonnegative response
and darkness force its first derivative to vanish. The diagonal and
two-coordinate restrictions then determine its entire second variation,
including terms for words whose slots cannot be interchanged.
-/

noncomputable section
namespace Distinctions.Memory

open RealInnerProductSpace Filter Topology Set

namespace SecondVariation

private theorem ratio {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (h0 : f 0 = 0) (hd : d 0 = 0) {a : ℝ} (ha : HasDerivAt d a 0) :
    Tendsto (fun t => f t / t ^ 2) (𝓝[>] 0) (𝓝 (a / 2)) := by
  have hh (x : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_id' x).pow 2
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hs (x : ℝ) (hx : 0 < x) : ∃ c ∈ Ioo 0 x, f x * (2 * c) = x ^ 2 * d c := by
    simpa only [h0, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      exists_ratio_hasDerivAt_eq_ratio_slope (fun s => s ^ 2) (fun s => 2 * s) hx
        (by fun_prop) (fun s _ => hh s) f d hcont.continuousOn (fun s _ => hf s)
  choose! c hc using hs
  have hc' : Tendsto c (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
      · exact eventually_nhdsWithin_of_forall fun x hx => (hc x hx).1.1.le
      · exact eventually_nhdsWithin_of_forall fun x hx => (hc x hx).1.2.le
    · exact eventually_nhdsWithin_of_forall fun x hx => (hc x hx).1.1
  have hlim := (ha.tendsto_slope_zero_right.comp hc').div_const 2
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
  have hxp : 0 < x := hx
  have hcp := (hc x hxp).1.1
  simp only [Function.comp_apply, zero_add, hd, sub_zero, smul_eq_mul]
  field_simp
  linarith only [(hc x hxp).2]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The limit along a ray is half the Hessian on that ray. -/
theorem directional {f : V → ℝ} (hf : Differentiable ℝ f)
    (h₂ : DifferentiableAt ℝ (fderiv ℝ f) 0) (hd : f 0 = 0) (hn : ∀ x, 0 ≤ f x) (v : V) :
    Tendsto (fun t : ℝ => f (t • v) / t ^ 2) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ f) 0 v v / 2)) := by
  let g (t : ℝ) := t • v
  have hg (t : ℝ) : HasDerivAt g v t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
  have hm : IsLocalMin f 0 := Eventually.of_forall fun x => hd.trans_le (hn x)
  have hz : g 0 = 0 := zero_smul _ _
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) (g 0) := by
    rw [hz]
    exact h₂.hasFDerivAt
  apply ratio (f := f ∘ g) (d := fun t => fderiv ℝ f (g t) v)
    (fun t => (hf (g t)).hasFDerivAt.comp_hasDerivAt t (hg t))
  · rw [Function.comp_apply, hz, hd]
  · simp [hz, hm.fderiv_eq_zero]
  · simpa only [Function.comp_apply, map_zero, add_zero] using
      (hD.comp_hasDerivAt 0 (hg 0)).clm_apply (hasDerivAt_const (0 : ℝ) v)



private theorem cosine_limit (r : ℝ) :
    Tendsto (fun t : ℝ => (1 - Real.cos (t * r)) / t ^ 2) (𝓝[>] 0) (𝓝 (r ^ 2 / 2)) := by
  apply ratio (d := fun t => Real.sin (t * r) * r)
  · intro t
    simpa using (((hasDerivAt_id' t).mul_const r).cos.const_sub 1)
  · simp
  · simp
  · simpa [sq] using (((hasDerivAt_id' (0 : ℝ)).mul_const r).sin.mul_const r)

/-- The transverse displacement coefficient of the rotation with
velocity vector w is sineFactor ‖w‖ t. At zero speed its value is
irrelevant, since it multiplies w = 0. -/
def sineFactor (r t : ℝ) := if r = 0 then t else Real.sin (t * r) / r

private theorem sine_limit (r : ℝ) :
    Tendsto (fun t : ℝ => sineFactor r t / t) (𝓝[>] 0) (𝓝 1) := by
  by_cases hz : r = 0
  · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun x hx => by simp [sineFactor, hz, (show 0 < x from hx).ne'])
  have h : HasDerivAt (sineFactor r) 1 0 := by
    unfold sineFactor
    simpa [sineFactor, hz, div_self] using (((hasDerivAt_id' (0 : ℝ)).mul_const r).sin.div_const r)
  have he : sineFactor r 0 = 0 := by simp [sineFactor]
  simpa only [zero_add, he, sub_zero, smul_eq_mul, inv_mul_eq_div] using
    h.tendsto_slope_zero_right

/-- The one-slot experiment at speed a. -/
def single (p a t : ℝ) := p / 2 * (1 - Real.cos (t * a))

/-- Section 30 with the lengths absorbed into the tangent vectors.
c is their bilinear response in the given chronological order. -/
def pair (p a b c t : ℝ) := p / 2 * (1 - Real.cos (t * a) * Real.cos (t * b)
  + sineFactor a t * sineFactor b t * c)

theorem single_limit (p a : ℝ) :
    Tendsto (fun t => single p a t / t ^ 2) (𝓝[>] 0) (𝓝 (p / 4 * a ^ 2)) := by
  convert (cosine_limit a).const_mul (p / 2) using 2
  · simp only [single]; ring
  · ring

theorem pair_limit (p a b c : ℝ) :
    Tendsto (fun t => pair p a b c t / t ^ 2) (𝓝[>] 0)
      (𝓝 (p / 4 * (a ^ 2 + b ^ 2 + 2*c))) := by
  have hcos : Tendsto (fun t => Real.cos (t * b)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t => Real.cos (t * b)) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  have ht := (((cosine_limit a).mul hcos).add (cosine_limit b)).add
    (((sine_limit a).mul (sine_limit b)).mul_const c)
  convert ht.const_mul (p / 2) using 2
  · unfold pair
    ring
  · ring



variable {G W : Type} [Group G] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {D : G → W →ₗ[ℝ] W} {p : ℝ} {n : ℕ} {g : Fin n → G} {w : Fin n → W}

/-- Unit time on one slot with all other slots idle. -/
def slot (i : Fin n) : Fin n → ℝ := Pi.single i 1

def coupling (D : G → W →ₗ[ℝ] W) (g : Fin n → G) (w : Fin n → W) (i j : Fin n) :=
  ⟪w i, D ((g i)⁻¹ * g j) (w j)⟫

/-- Smoothness of the joint click function, plus only its one-slot and
two-slot restrictions. The latter are tested in the word's given order.
No formula for three or more active slots enters the hypotheses. -/
structure Experiment (p : ℝ) (D : G → W →ₗ[ℝ] W) (g : Fin n → G) (w : Fin n → W) where
  Q : (Fin n → ℝ) → ℝ
  nonneg : ∀ x, 0 ≤ Q x
  dark : Q 0 = 0
  diff : Differentiable ℝ Q
  twice : DifferentiableAt ℝ (fderiv ℝ Q) 0
  one : ∀ i (t : ℝ), Q (t • slot i) = single p ‖w i‖ t
  two : ∀ i j, i < j → ∀ t : ℝ, Q (t • (slot i + slot j)) =
    pair p ‖w i‖ ‖w j‖ (coupling D g w i j) t

namespace Experiment
variable (A : Experiment p D g w)

def H := fderiv ℝ (fderiv ℝ A.Q) 0

theorem diagonal (i : Fin n) : A.H (slot i) (slot i) = p / 2 * ‖w i‖ ^ 2 := by
  have h := directional A.diff A.twice A.dark A.nonneg (slot i)
  simp only [A.one] at h
  unfold H
  linarith only [tendsto_nhds_unique h (single_limit p ‖w i‖)]

theorem cross (i j : Fin n) (hij : i < j) :
    A.H (slot i) (slot j) + A.H (slot j) (slot i) = p * coupling D g w i j := by
  have h := directional A.diff A.twice A.dark A.nonneg (slot i + slot j)
  simp only [A.two i j hij] at h
  have he := tendsto_nhds_unique h (pair_limit p ‖w i‖ ‖w j‖ (coupling D g w i j))
  change A.H (slot i + slot j) (slot i + slot j) / 2 = _ at he
  simp only [map_add, ContinuousLinearMap.add_apply, A.diagonal] at he
  linarith only [he]

/-- Evaluating the full Hessian along equal times adds exactly the ordered
coefficients, even before establishing reciprocity. -/
theorem full : A.H 1 1 / 2 = p / 4 * ordered D g w := by
  let F (i j : Fin n) := if i < j then 2 * coupling D g w i j
    else if i = j then ‖w i‖ ^ 2 else 0
  let B (i j : Fin n) := A.H (slot i) (slot j)
  have hb (i j : Fin n) : B i j + B j i = p / 2 * (F i j + F j i) := by
    unfold B
    rcases lt_trichotomy i j with h|h|h
    · simp only [F, if_pos h, if_neg h.asymm, if_neg h.ne', A.cross i j h]
      ring
    · subst j
      simp [F, A.diagonal]
      ring
    · rw [add_comm, A.cross j i h]
      simp only [F, if_pos h, if_neg h.asymm, if_neg h.ne']
      ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => hb i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  rw [Finset.sum_comm (f := fun i j => B j i), Finset.sum_comm (f := fun i j => F j i)] at hs
  have h1 : (1 : Fin n → ℝ) = ∑ i, slot i := (Finset.univ_sum_single (1 : Fin n → ℝ)).symm
  have h2 : A.H 1 1 = ∑ i, ∑ j, B i j := by
    rw [h1, map_sum A.H, ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => map_sum _ _ _
  rw [h2]
  change _ = p / 4 * ∑ i, ∑ j, F i j
  linarith only [hs]

theorem limit :
    Tendsto (fun t : ℝ => A.Q (t • (1 : Fin n → ℝ)) / t ^ 2) (𝓝[>] 0)
      (𝓝 (p / 4 * ordered D g w)) := by
  rw [← A.full]
  exact directional A.diff A.twice A.dark A.nonneg 1

end Experiment

/-- The ordered word law is a consequence of the smooth response and
the single and pair calibrations. -/
theorem word_law (hp : 0 < p) (hid : D 1 = LinearMap.id)
    (test : ∀ (n : ℕ) (g : Fin n → G) (w : Fin n → W), Experiment p D g w) :
    WordLaw p D := by
  refine ⟨hp, hid, fun n g w => ?_⟩
  let A := test n g w
  exact ⟨fun t => A.Q (t • (1 : Fin n → ℝ)), fun _ => A.nonneg _, A.limit⟩

end SecondVariation

end Distinctions.Memory
