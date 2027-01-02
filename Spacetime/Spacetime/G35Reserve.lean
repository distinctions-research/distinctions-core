module

public import Spacetime.Triangles
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! G35, Flux §4. The path bound after the occupied charge interval has
been divided into cells. No model of a charge measurement is assumed. -/
@[expose] public section
noncomputable section
namespace G35.Reserve
open Finset Real

def wave (t : ℝ) (i : ℕ) := sin (i*t)
def energy (n : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range n, x (i+1)^2
def overlap (n : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range n, x (i+1)*x (i+2)

theorem recurrence (t : ℝ) (i : ℕ) :
    wave t i + wave t (i+2) = 2*cos t * wave t (i+1) := by
  unfold wave
  rw [show (i:ℝ)*t = ((i:ℝ)+1)*t-t by ring, Nat.cast_add, Nat.cast_ofNat,
    show ((i:ℝ)+2)*t = ((i:ℝ)+1)*t+t by ring, Nat.cast_add, Nat.cast_one,
    sin_sub, sin_add]
  ring

/-- Boundary flux is retained until the final site. -/
theorem identity (t : ℝ) (n : ℕ) (z : ℕ → ℝ) :
    let w := wave t
    let x := fun i => w i * z i
    2*cos t * energy n x - 2*overlap n x + w n*w (n+1)*z (n+1)^2 =
      ∑ i ∈ range n, w (i+1)*w (i+2)*(z (i+1)-z (i+2))^2 := by
  intro w x
  induction n with
  | zero => simp [energy, overlap, w, wave]
  | succ n ih =>
    unfold energy overlap at *
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    have e : 2*cos t*w (n+1) = w n + w (n+2) := (recurrence t n).symm
    unfold x at *
    linear_combination ih + w (n+1)*z (n+1)^2 * e

def angle (n : ℕ) : ℝ := π / (n+1 : ℝ)

theorem endpoint (n : ℕ) : wave (angle n) (n+1) = 0 := by
  unfold wave angle
  rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity), sin_pi]

theorem interior {n i : ℕ} (hi : 0 < i) (hn : i ≤ n) : 0 < wave (angle n) i := by
  unfold wave angle
  apply sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_of_le hn) pi_pos

theorem path_bound (n : ℕ) (x : ℕ → ℝ) (hx : x (n+1) = 0) :
    overlap n x ≤ cos (angle n) * energy n x := by
  let w := wave (angle n)
  let z := fun i => x i / w i
  let y := fun i => w i * z i
  have same (i : ℕ) (h : 0 < i) (k : i ≤ n+1) : y i = x i := by
    rcases k.eq_or_lt with rfl | hlt
    · simp [y, w, hx, endpoint]
    · exact mul_div_cancel₀ _ (interior h (Nat.le_of_lt_succ hlt)).ne'
  have E : energy n y = energy n x := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [same _ (by omega) (by omega)]
  have O : overlap n y = overlap n x := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [same (i+1) (by omega) (by omega), same (i+2) (by omega) (by omega)]
  have h := identity (angle n) n z
  change 2*cos (angle n) * energy n y - 2*overlap n y +
    w n*w (n+1)*z (n+1)^2 = _ at h
  rw [E,O,show w (n+1) = 0 from endpoint n, mul_zero, zero_mul, add_zero] at h
  suffices 0 ≤ 2*cos (angle n) * energy n x - 2*overlap n x by linarith
  rw [h]
  apply sum_nonneg
  intro i hi
  have := mem_range.mp hi
  apply mul_nonneg _ (sq_nonneg _)
  apply mul_nonneg (interior (by omega) (by omega)).le
  by_cases he : i+2 = n+1
  · rw [he,endpoint]
  · exact (interior (by omega) (by omega)).le

theorem sharp (n : ℕ) (hn : 0 < n) :
    let w := wave (angle n)
    0 < energy n w ∧ overlap n w = cos (angle n) * energy n w := by
  intro w
  constructor
  · exact sum_pos (fun i hi => pow_pos (interior (Nat.succ_pos i) (mem_range.mp hi)) 2)
      (nonempty_range_iff.mpr hn.ne')
  · have h := identity (angle n) n (fun _ => 1)
    simp [endpoint] at h
    unfold w
    linarith

/-- L = n cells. The physical reduction to the overlap is a hypothesis. -/
theorem fidelity (n : ℕ) (x : ℕ → ℝ) (hx : x (n+1) = 0)
    (unit : energy n x = 1) (F : ℝ) (score : 2*F ≤ 1 + overlap n x) :
    F ≤ (1 + cos (angle n))/2 := by
  have h := path_bound n x hx
  rw [unit] at h
  linarith


theorem strict_ceiling (n : ℕ) :
    (1 + cos (angle n))/2 < 1 := by
  have h0 : 0 < angle n := by unfold angle; positivity
  have hπ : angle n ≤ π := by
    unfold angle
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) n)]
  have t := strictAntiOn_cos (show (0:ℝ) ∈ Set.Icc (0:ℝ) π from ⟨le_rfl,pi_pos.le⟩)
    (show angle n ∈ Set.Icc (0:ℝ) π from ⟨h0.le,hπ⟩) h0
  rw [cos_zero] at t
  linarith
end G35.Reserve
