module

public import Distinctions.Memory.Transfer
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # An invariant Euclidean form on the full preparation span

The normalization plane need not pass through zero. Restricting this
quadratic form to that plane supplies its own center by minimization.
-/

noncomputable section
namespace Distinctions.Memory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure InvariantForm (K : Body V) where
  B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  symm : ∀ x y, B x y = B y x
  pos : ∀ x, x ≠ 0 → 0 < B x x
  invariant : ∀ (C : Gate K) x y, B (C.U x) (C.U y) = B x y

namespace InvariantForm
variable {K : Body V} (F : InvariantForm K)

def q (x : V) : ℝ := F.B x x

@[simp] theorem zero : F.q 0 = 0 := by simp [q]

theorem nonneg (x : V) : 0 ≤ F.q x := by
  by_cases hx : x = 0
  · simp [hx]
  exact (F.pos x hx).le

theorem fixed (C : Gate K) (x : V) : F.q (C.U x) = F.q x := F.invariant C x x

theorem scale (r : ℝ) (x : V) : F.q (r • x) = r^2 * F.q x := by
  simp only [q,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem sum (x y : V) : F.q (x+y) = F.q x + 2*F.B x y + F.q y := by
  simp only [q,map_add,LinearMap.add_apply,F.symm y x]
  ring

def core : InnerProductSpace.Core ℝ V where
  inner x y := F.B x y
  conj_inner_symm x y := by simpa using F.symm y x
  re_inner_nonneg x := F.nonneg x
  add_left x y z := by simp
  smul_left x y r := by simp
  definite x hx := by by_contra h; exact (F.pos x h).ne' hx

variable [FiniteDimensional ℝ V]
def continuousB : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ F.B)

theorem analytic (x : V) : AnalyticAt ℝ F.q x :=
  (F.continuousB.analyticAt_bilinear (x,x)).comp (f:=fun y => (y,y)) (analyticAt_id.prod analyticAt_id)

theorem continuous : Continuous F.q := continuous_iff_continuousAt.mpr
  fun x => (F.analytic x).continuousAt

end InvariantForm
end Distinctions.Memory
