module

public import Distinctions.Gravity.Ward
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Distinctions.Gravity
open Finset
def freq (x : ℝ) := 2*Real.sin (x/2)
def lap (x : ℝ) := 2-2*Real.cos x
theorem product_phase (x y : ℝ) :
    freq (x+y) * freq (x-y) = lap x - lap y := by
  let A := (x+y)/2
  let B := (x-y)/2
  have hx : Real.cos x = Real.cos A * Real.cos B - Real.sin A * Real.sin B := by
    rw [← Real.cos_add,show A+B=x by unfold A B; ring]
  have hy : Real.cos y = Real.cos A * Real.cos B + Real.sin A * Real.sin B := by
    rw [← Real.cos_sub,show A-B=y by unfold A B; ring]
  unfold freq lap
  rw [hx,hy]; unfold A B; ring

variable {I : Type} [Fintype I]
def energy (a p : I → ℝ) (m : ℝ) := m + ∑ i, a i * lap (p i)
def total (p l : I → ℝ) (i : I) := freq (p i + l i)
def raised (a p l : I → ℝ) (i : I) := a i * freq (p i - l i)

theorem off_shell (a p l : I → ℝ) (m : ℝ) :
    dot (total p l) (raised a p l) = energy a p m - energy a l m := by
  unfold energy
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold total raised
  rw [← mul_sub,← product_phase]
  ring

theorem on_shell (a p l k : I → ℝ) (g : I → I → ℝ)
    (hg : divT (total p l) g = k) (m : ℝ)
    (hp : energy a p m = 0) (hl : energy a l m = 0) :
    divT (total p l) (stress4 (total p l) k g (raised a p l)) = 0 := by
  funext j
  rw [ward _ _ _ hg,off_shell _ _ _ m,hp,hl,sub_self,zero_mul]
  rfl

theorem propagate {V : Type} [Zero V] (step : ℕ → V → V → V)
    (hz : ∀ n, step n 0 0 = 0) (c : ℕ → V)
    (c0 : c 0 = 0) (c1 : c 1 = 0) (h : ∀ n, c (n+2) = step n (c n) (c (n+1))) :
    ∀ n, c n = 0 := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact c0
  | one => exact c1
  | more n h0 h1 => rw [h n,h0,h1,hz n]

/-- A changing collision is detected by the spatial sine charge.
The four-point identity is an input to this polynomial obstruction. -/
theorem collision (a b t U : ℝ) (hd : a ≠ b) (ht : t ≠ 0)
    (hw : ((a-b)*t)*U=0) : U=0 :=
  (mul_eq_zero.mp hw).resolve_left (mul_ne_zero (sub_ne_zero.mpr hd) ht)
end Distinctions.Gravity
