module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# How long to wait between probes

The first slot of the block is t. Exactly j changes have been seen
between earlier probes. The square root must come before the binary
logarithm. The minimum block has four slots.
-/

namespace Distinctions.Observer.ProbeScale

def exponent (t j : ℕ) := max 2 (Nat.sqrt (t / (j+1))).log2

def width (t j : ℕ) := 2 ^ exponent t j

theorem floor (t j : ℕ) : 4 ≤ width t j :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ exponent t j from le_max_left _ _)

/-- Every dyadic threshold above the four-slot floor is exact. -/
theorem cutoff {t j k : ℕ} (hk : 2 < k) :
    2 ^ k ≤ width t j ↔ (2 ^ k)^2 * (j+1) ≤ t := by
  have h : (2:ℕ) ^ k ≤ width t j ↔ k ≤ exponent t j :=
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)
  rw [h,exponent,le_max_iff,or_iff_right (not_le.mpr hk),
    ← Nat.le_div_iff_mul_le (by omega : 0 < j+1),← Nat.le_sqrt']
  by_cases he : Nat.sqrt (t/(j+1)) = 0
  · rw [he,Nat.log2_zero]
    simp [show 0 < k by omega,show ¬ k ≤ 0 by omega]
  · exact Nat.le_log2 he

theorem certificate (t j : ℕ) :
    (width t j = 4 ∨ width t j ^ 2 * (j+1) ≤ t) ∧
    t < 4 * width t j ^ 2 * (j+1) := by
  have h : 2 ≤ exponent t j := le_max_left _ _
  constructor
  · rcases h.eq_or_lt with he|hl
    · left
      rw [width,← he]
      decide
    · right
      exact (cutoff hl).mp le_rfl
  · have hu := (cutoff (t := t) (j := j) (k := exponent t j + 1) (by omega)).not.mp
      (not_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)))
    rw [pow_succ] at hu
    change ¬ (width t j * 2)^2 * (j+1) ≤ t at hu
    nlinarith

theorem growth {j k : ℕ} (t : ℕ) (hj : j ≤ k) :
    width (t + width t j) k ≤ 2 * width t j := by
  apply le_of_not_gt
  intro he
  have h : 2 ≤ exponent t j := le_max_left _ _
  change 2 * 2 ^ exponent t j < 2 ^ exponent (t + width t j) k at he
  rw [mul_comm,← pow_succ] at he
  have ha : exponent t j + 1 < exponent (t + width t j) k :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he
  have hb := (cutoff (j := k) (t := t + width t j) (k := exponent t j + 2) (by omega)).mp
    (Nat.pow_le_pow_right (by decide) ha)
  rw [pow_add] at hb
  change (width t j * 2^2)^2 * (k+1) ≤ t + width t j at hb
  have hc := (certificate t j).2
  have hd := Nat.mul_le_mul_left ((width t j * 2^2)^2) (Nat.succ_le_succ hj)
  have hf := floor t j
  have hg : width t j ≤ width t j ^ 2 * (j+1) := by
    nlinarith [Nat.zero_le (width t j ^ 2 * j)]
  nlinarith

theorem bits {L : ℕ} (h : 4 ≤ L) : 2*L ≤ 2^(L-1) := by
  induction L, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-1 = n-1+1 by omega,pow_succ]
    omega

theorem seed (t j k : ℕ) (hj : j ≤ k) :
    width (t + width t j) k ≤ 2 ^ (width t j - 1) :=
  (growth t hj).trans (bits (floor t j))

theorem exact_width {t j k : ℕ} (hk : 2 < k)
    (hl : (2 ^ k)^2 * (j+1) ≤ t) (hu : t < (2^(k+1))^2 * (j+1)) :
    width t j = 2^k := by
  have h := (cutoff hk).mpr hl
  have h' := (cutoff (t := t) (j := j) (k := k+1) (by omega)).not.mpr (not_le.mpr hu)
  unfold width at *
  rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h h'
  rw [show exponent t j = k by omega]

theorem regression :
    width 4095 0 = 32 ∧ width 4096 0 = 64 ∧
    width 4095 3 = 16 ∧ width 4096 3 = 32 := by
  exact ⟨exact_width (k := 5) (by decide) (by decide) (by decide),
    exact_width (k := 6) (by decide) (by decide) (by decide),
    exact_width (k := 4) (by decide) (by decide) (by decide),
    exact_width (k := 5) (by decide) (by decide) (by decide)⟩

end Distinctions.Observer.ProbeScale
