module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lower bound for occupation of a failure sector

The input to the estimate in *Gravity to Common World CIX* is a nearest
ready energy line for each normalized total mode, Parseval on the remaining
lines, and two norm bounds from the block equations. The coupling is a
bounded linear map. We derive the tail estimate and the bound on each mode,
then average with nonnegative weights. Identification of this finite average
with the infinite-time mean is an explicit dephasing hypothesis.

The exact result at the end assumes the affine form of the coupling.
Generic rigidity, spectral dephasing and the evolution law are outside this file.
-/

namespace Distinctions.Observer.DarkPort

open Finset

/-- A tie at the nearest energy is harmless. All other lines lie at
least half the ready gap away from the total energy. -/
theorem half_gap {a b z δ : ℝ} (gap : δ ≤ |b - a|) (near : |a - z| ≤ |b - z|) :
    δ / 2 ≤ |b - z| := by
  have h := gap.trans (abs_sub_le b z a)
  rw [abs_sub_comm z a] at h
  linarith

section Quantitative

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [Fintype ι] [DecidableEq ι]

/-- Data for a single normalized vector in a total eigenspace at energy
`z`. Here `energy` and `e` describe the ready lines, with amplitudes `c`.
The two block bounds come from bounding the norms of the adjoint coupling
on `y` and the shifted failed-sector Hamiltonian on `y`, respectively. -/
structure Mode (A : E →L[𝕜] F) (energy : ι → ℝ) (e : ι → E) (W : ℝ) where
  z : ℝ
  i : ι
  x : E
  y : F
  c : ι → 𝕜
  unit : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1
  nearest : ∀ j, |energy i - z| ≤ |energy j - z|
  parseval : ‖x - c i • e i‖ ^ 2 = ∑ j ∈ univ.erase i, ‖c j‖ ^ 2
  readyBlock : ∑ j, ((energy j - z) * ‖c j‖) ^ 2 ≤ (‖A‖ * ‖y‖) ^ 2
  failedBlock : ‖A x‖ ≤ W * ‖y‖

variable {A : E →L[𝕜] F} {energy : ι → ℝ} {e : ι → E} {W δ m : ℝ}

/-- The first block bounds the norm outside the chosen ready line. -/
theorem tail_bound (v : Mode A energy e W) (hδ : 0 < δ)
    (gap : ∀ j k, j ≠ k → δ ≤ |energy j - energy k|) :
    ‖v.x - v.c v.i • e v.i‖ ≤ 2 * ‖A‖ * ‖v.y‖ / δ := by
  have hs : (δ / 2 * ‖v.x - v.c v.i • e v.i‖) ^ 2 ≤ (‖A‖ * ‖v.y‖) ^ 2 := by
    rw [mul_pow, v.parseval, Finset.mul_sum]
    refine le_trans ?_ v.readyBlock
    refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg
      (s := univ.erase v.i) (fun _ => sq_nonneg _))
    refine Finset.sum_le_sum fun j hj => ?_
    have h := half_gap (gap j v.i (mem_erase.mp hj).1) (v.nearest j)
    have hj' := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr h
    rw [sq_abs] at hj'
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hj' (sq_nonneg _)
  have h := (sq_le_sq₀ (by positivity) (by positivity)).mp hs
  apply (le_div_iff₀ hδ).mpr
  linarith

/-- Apply the line lower bound to the nearest component, charging the
discarded part both in the input norm and in the image under `A`. -/
theorem mode_bound (v : Mode A energy e W) (hδ : 0 < δ)
    (gap : ∀ j k, j ≠ k → δ ≤ |energy j - energy k|)
    (lines : ∀ j, ‖e j‖ = 1) (hm : 0 ≤ m) (coupling : ∀ j, m ≤ ‖A (e j)‖) :
    m * ‖v.x‖ ≤ (W + 4 * ‖A‖ ^ 2 / δ) * ‖v.y‖ := by
  let p := v.c v.i • e v.i
  have hmp : m * ‖p‖ ≤ ‖A p‖ := by
    dsimp [p]
    rw [map_smul, norm_smul, norm_smul, lines, mul_one, mul_comm m]
    exact mul_le_mul_of_nonneg_left (coupling v.i) (norm_nonneg _)
  have hma : m ≤ ‖A‖ := by
    simpa [lines] using (coupling v.i).trans (A.le_opNorm (e v.i))
  have hp : ‖A p‖ ≤ ‖A v.x‖ + ‖A‖ * ‖v.x - p‖ := by
    calc
      _ = ‖A v.x - A (v.x - p)‖ := by rw [map_sub, sub_sub_cancel]
      _ ≤ ‖A v.x‖ + ‖A (v.x - p)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl (A.le_opNorm _)
  have hx : ‖v.x‖ ≤ ‖p‖ + ‖v.x - p‖ := by
    simpa only [add_sub_cancel] using norm_add_le p (v.x - p)
  calc
    _ ≤ m * (‖p‖ + ‖v.x - p‖) := mul_le_mul_of_nonneg_left hx hm
    _ ≤ W * ‖v.y‖ + 2 * ‖A‖ * ‖v.x - p‖ := by
      have hr := mul_le_mul_of_nonneg_right hma (norm_nonneg (v.x - p))
      linarith only [hr, hmp, hp, v.failedBlock]
    _ ≤ W * ‖v.y‖ + 2 * ‖A‖ * (2 * ‖A‖ * ‖v.y‖ / δ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (tail_bound v hδ gap) (by positivity))
    _ = _ := by ring

/-- Failure probability of a normalized mode. The zero-coupling case
gives the trivial lower bound zero, including at zero bandwidth. -/
theorem failure_bound (v : Mode A energy e W) (hδ : 0 < δ)
    (gap : ∀ j k, j ≠ k → δ ≤ |energy j - energy k|)
    (lines : ∀ j, ‖e j‖ = 1) (hm : 0 ≤ m) (coupling : ∀ j, m ≤ ‖A (e j)‖) :
    m ^ 2 / (m ^ 2 + (W + 4 * ‖A‖ ^ 2 / δ) ^ 2) ≤ ‖v.y‖ ^ 2 := by
  rcases hm.eq_or_lt with h | h
  · simp [← h, sq_nonneg]
  have hv := mode_bound v hδ gap lines hm coupling
  have hs := (sq_le_sq₀ (mul_nonneg hm (norm_nonneg _))
    ((mul_nonneg hm (norm_nonneg _)).trans hv)).mpr hv
  rw [mul_pow, mul_pow] at hs
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hs, congrArg (fun r : ℝ => m ^ 2 * r) v.unit]

/-- Index occupied total eigenspaces by `κ`, taking the normalized
projection in each, including all coherences within a degenerate space.
No separation of total energies is required by the bound. -/
theorem time_average_bound {κ : Type*} [Fintype κ] (v : κ → Mode A energy e W)
    (weight : κ → ℝ) (nonneg : ∀ k, 0 ≤ weight k) (mass : ∑ k, weight k = 1)
    (hδ : 0 < δ) (gap : ∀ j k, j ≠ k → δ ≤ |energy j - energy k|)
    (lines : ∀ j, ‖e j‖ = 1) (hm : 0 ≤ m) (coupling : ∀ j, m ≤ ‖A (e j)‖)
    {mean : ℝ} (dephased : mean = ∑ k, weight k * ‖(v k).y‖ ^ 2) :
    m ^ 2 / (m ^ 2 + (W + 4 * ‖A‖ ^ 2 / δ) ^ 2) ≤ mean := by
  rw [dephased]
  have h := Finset.sum_le_sum (s := univ) fun k _ =>
    mul_le_mul_of_nonneg_left (failure_bound (v k) hδ gap lines hm coupling) (nonneg k)
  rwa [← Finset.sum_mul, mass, one_mul] at h

end Quantitative

/-- If a coupling is already known to be affine in the ready Hamiltonian,
two distinct occupied energies in its kernel force the coupling to vanish.
The affine form and the two kernel conditions are separate hypotheses. -/
theorem two_dark_lines {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    (A G : X →ₗ[K] X) {a b s t : K} {v w : X}
    (affine : ∀ x, A x = a • G x + b • x)
    (different : s ≠ t) (hv : v ≠ 0) (hw : w ≠ 0)
    (ev : G v = s • v) (ew : G w = t • w)
    (dv : A v = 0) (dw : A w = 0) : A = 0 := by
  rw [affine, ev, smul_smul, ← add_smul] at dv
  rw [affine, ew, smul_smul, ← add_smul] at dw
  have hs := (smul_eq_zero.mp dv).resolve_right hv
  have ht := (smul_eq_zero.mp dw).resolve_right hw
  have ha : a = 0 := by
    apply (mul_eq_zero.mp (show a * (s - t) = 0 from ?_)).resolve_right (sub_ne_zero.mpr different)
    rw [mul_sub, sub_eq_zero]
    exact add_right_cancel (hs.trans ht.symm)
  have hb : b = 0 := by simpa [ha] using hs
  ext x
  simp [affine, ha, hb]

end Distinctions.Observer.DarkPort
