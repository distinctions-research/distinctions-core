module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounded jumps and an exponential transfer bound

Common World to Gravity LXVIII, bounded-jump route. A cut at p describes
the entire subspace of amplitudes with tally at most p. The calculus only
needs a family of sets. It also works for arbitrary internal multiplicity.

A bound on a detector pulls back along an operation. Costs multiply
under temporal composition and add under superposition. No step assumes
that two times commute or that the amplitude is normalized.
-/

noncomputable section
namespace Distinctions.Front
open Filter Topology Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : ℝ → Set E} {θ c d : ℝ} {A B : E →L[ℝ] E}

/-- A single local move can increase the tally by at most k. -/
def Jump (X : ℝ → Set E) (A : E →L[ℝ] E) (k : ℝ) : Prop :=
  ∀ p : ℝ, ∀ x ∈ X p, A x ∈ X (p+k)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Weighted response to every input below a cut. -/
def Envelope (X : ℝ → Set E) (θ : ℝ) (D : E →L[ℝ] Y) (m : ℝ) : Prop :=
  ∀ p : ℝ, ∀ x ∈ X p, ‖D x‖ ≤ m * Real.exp (θ*p) * ‖x‖

/-- Pullback by an operation costs at most c for every detector. -/
structure Cost (X : ℝ → Set E) (θ : ℝ) (A : E →L[ℝ] E) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  bound : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : E →L[ℝ] F) {m : ℝ}, 0 ≤ m → Envelope X θ D m →
      Envelope X θ (D.comp A) (m*c)

theorem Jump.cost {k : ℝ} (h : Jump X A k) (θ : ℝ) :
    Cost X θ A (‖A‖ * Real.exp (θ*k)) := by
  refine ⟨by positivity, ?_⟩
  intro F _ _ D m hm hd p x hx
  calc
    _ ≤ m * Real.exp (θ * (p+k)) * ‖A x‖ := hd _ _ (h p x hx)
    _ ≤ m * Real.exp (θ * (p+k)) * (‖A‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm x) (by positivity)
    _ = _ := by rw [mul_add, Real.exp_add]; ring

namespace Cost

theorem mono (h : Cost X θ A c) (hc : c ≤ d) : Cost X θ A d := by
  refine ⟨h.nonneg.trans hc, ?_⟩
  intro F _ _ D m hm hd p x hx
  apply le_trans (h.bound D hm hd p x hx)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc hm) (Real.exp_pos _).le) (norm_nonneg x)

theorem zero (X : ℝ → Set E) (θ : ℝ) : Cost X θ 0 0 := by
  refine ⟨le_rfl, ?_⟩
  intro F _ _ D m hm hd p x hx
  simp

theorem one (X : ℝ → Set E) (θ : ℝ) : Cost X θ 1 1 := by
  refine ⟨zero_le_one, ?_⟩
  intro F _ _ D m hm hd p x hx
  simpa using hd p x hx

theorem add (h : Cost X θ A c) (g : Cost X θ B d) : Cost X θ (A+B) (c+d) := by
  refine ⟨add_nonneg h.nonneg g.nonneg, ?_⟩
  intro F _ _ D m hm hd p x hx
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add]
  apply (norm_add_le _ _).trans
  apply (add_le_add (h.bound D hm hd p x hx) (g.bound D hm hd p x hx)).trans
  exact le_of_eq (by ring)

theorem mul (h : Cost X θ A c) (g : Cost X θ B d) : Cost X θ (A*B) (c*d) := by
  refine ⟨mul_nonneg h.nonneg g.nonneg, ?_⟩
  intro F _ _ D m hm hd p x hx
  rw [← mul_assoc]
  exact g.bound _ (mul_nonneg hm h.nonneg) (h.bound D hm hd) p x hx

theorem smul (h : Cost X θ A c) (s : ℝ) : Cost X θ (s • A) (|s| * c) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg, ?_⟩
  intro F _ _ D m hm hd p x hx
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul, norm_smul,
    Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (h.bound D hm hd p x hx) (abs_nonneg s)).trans
  exact le_of_eq (by ring)

theorem pow (h : Cost X θ A c) (n : ℕ) : Cost X θ (A ^ n) (c ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one X θ
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem sum {ι : Type*} {f : ι → E →L[ℝ] E} {w : ι → ℝ}
    (s : Finset ι) (h : ∀ i, Cost X θ (f i) (w i)) :
    Cost X θ (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero X θ
  | @insert i s his ih =>
    rw [sum_insert his, sum_insert his]
    exact (h i).add ih

/-- Both approximants and their certified costs may vary. -/
theorem limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → E →L[ℝ] E} {w : ι → ℝ}
    (hf : Tendsto f l (𝓝 A)) (hw : Tendsto w l (𝓝 c)) (h : ∀ i, Cost X θ (f i) (w i)) :
    Cost X θ A c := by
  refine ⟨ge_of_tendsto hw (Eventually.of_forall fun i => (h i).nonneg), ?_⟩
  intro F _ _ D m hm hd p x hx
  have hd' : Continuous (fun U : E →L[ℝ] E => ‖D (U x)‖) :=
    (D.continuous.comp (continuous_id.clm_apply continuous_const)).norm
  have hl := (hd'.tendsto A).comp hf
  exact le_of_tendsto_of_tendsto hl
    (((hw.const_mul m).mul_const (Real.exp (θ*p))).mul_const ‖x‖)
    (Eventually.of_forall fun i => (h i).bound D hm hd p x hx)

/-- Sum the ordered series in the operator norm. -/
theorem exponential [CompleteSpace E] (h : Cost X θ A c) :
    Cost X θ (NormedSpace.exp ℝ A) (Real.exp c) := by
  have hA := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) A
  have hc := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) c
  rw [Real.exp_eq_exp_ℝ]
  refine limit hA hc ?_
  intro s
  refine sum s fun i => ?_
  simp only [smul_eq_mul]
  simpa only [abs_of_nonneg (show 0 ≤ (i.factorial : ℝ)⁻¹ by positivity)] using
    (h.pow i).smul ((i.factorial : ℝ)⁻¹)

end Cost
end Distinctions.Front
