module

public import Distinctions.Memory.CriticalChart

@[expose] public section

/-!
# Analytic critical points either have finite order or the function is locally constant

At a point where the n-th derivative vanishes but the next one does
not, a scalar component of the n-th derivative supplies a regular equation.
Its zero set contains the full n-th derivative zero set.
-/

noncomputable section
namespace Distinctions.Memory.Critical
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {x : E}

theorem flat (ha : AnalyticAt ℝ f x)
    (h : ∀ n : ℕ, iteratedFDeriv ℝ (n + 1) f x = 0) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨p,r,hp⟩ := ha
  have ht : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).sub
      (tendsto_const_nhds (x := x))
  filter_upwards [ht (EMetric.ball_mem_nhds 0 hp.r_pos)] with y hy
  have hyd := hp.hasSum_iteratedFDeriv (y := y-x) hy
  rw [add_sub_cancel] at hyd
  rw [← hyd.tsum_eq, tsum_eq_single 0]
  · simp [iteratedFDeriv_zero_apply]
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => simp [h]

/-- Evaluate a continuous multilinear map at a fixed tuple. -/
private def atTuple {n : ℕ} (v : Fin n → E) : (E [×n]→L[ℝ] ℝ) →L[ℝ] ℝ where
  toFun T := T v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const v

theorem regular_equation (ha : AnalyticAt ℝ f x) {n : ℕ}
    (hn : iteratedFDeriv ℝ (n + 1) f x ≠ 0) :
    ∃ g : E → ℝ, AnalyticAt ℝ g x ∧ fderiv ℝ g x ≠ 0 ∧
      ∀ y, iteratedFDeriv ℝ n f y = 0 → g y = 0 := by
  obtain ⟨m,hm⟩ : ∃ m, iteratedFDeriv ℝ (n+1) f x m ≠ 0 := by
    by_contra! h
    exact hn (ContinuousMultilinearMap.ext h)
  let T := atTuple (Fin.tail m)
  have h₁ : AnalyticAt ℝ (iteratedFDeriv ℝ n f) x := by
    have h₂ : AnalyticOnNhd ℝ f {x} := by simpa [AnalyticOnNhd]
    exact h₂.iteratedFDeriv n x (mem_singleton _)
  refine ⟨T ∘ iteratedFDeriv ℝ n f, (T.analyticAt _).comp h₁, ?_, ?_⟩
  · rw [iteratedFDeriv_succ_apply_left] at hm
    rw [fderiv_comp x T.differentiableAt h₁.differentiableAt, T.hasFDerivAt.fderiv]
    intro h
    exact hm (DFunLike.congr_fun h (m 0))
  · intro y hy
    rw [Function.comp_apply, hy, map_zero]

end Distinctions.Memory.Critical
