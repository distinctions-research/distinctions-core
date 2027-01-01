module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rigidity of the quadratic weights under a pace harmonic

For even real weights, a positive harmonic `k` gives two kinds of
Fourier pair. Two positive indices add to `k`, or the positive index
`n + k` pairs with the negative index `-n`. We take these two equations
as input. All conclusions concern the positive indices only.

Nonnegativity forces the weights below `k` to vanish. The remaining
weights are linear on multiples of `k` and vanish elsewhere. This
description also gives the converse, including nonprimitive periods.
-/

namespace Distinctions.Observer.Pace

/-- Equations for the two signs of the paired indices at harmonic `k`. -/
structure Pairing (w : ℕ → ℝ) (k : ℕ) : Prop where
  same : ∀ n m : ℕ, 0 < n → 0 < m → n + m = k →
    (m : ℝ) * w n + (n : ℝ) * w m = 0
  opposite : ∀ n : ℕ, 0 < n →
    (n : ℝ) * w (n + k) - ((n + k : ℕ) : ℝ) * w n = 0

/-- No proper divisor of the cycle is a period of every active mode. -/
def Primitive (w : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, 1 < d → ∃ n : ℕ, 0 < n ∧ w n ≠ 0 ∧ ¬d ∣ n

/-- The family supported on harmonics of `k`, with slope `c`. -/
noncomputable def harmonicWeights (k : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  if k ∣ n then (n : ℝ) * c else 0

variable {w : ℕ → ℝ} {k j n : ℕ}

/-- Same-sign pairs eliminate the first `k - 1` positive indices. -/
theorem below_eq_zero (hw : ∀ i, 0 < i → 0 ≤ w i) (h : Pairing w k)
    (hn : 0 < n) (hnk : n < k) : w n = 0 := by
  have hm : 0 < k - n := by omega
  have eq := h.same n (k - n) hn hm (Nat.add_sub_of_le hnk.le)
  have hz := (add_eq_zero_iff_of_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hw n hn))
    (mul_nonneg (Nat.cast_nonneg _) (hw _ hm))).mp eq
  exact (mul_eq_zero.mp hz.1).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

/-- The opposite-sign equation transports the slope along one residue class. -/
theorem slope_step (h : Pairing w k) (hn : 0 < n) :
    w (n + k) / ((n + k : ℕ) : ℝ) = w n / n := by
  have hnk : 0 < n + k := by omega
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hnk.ne') (Nat.cast_ne_zero.mpr hn.ne')).mpr
  rw [mul_comm, sub_eq_zero.mp (h.opposite n hn), mul_comm]

/-- Classification for one positive harmonic, without assuming a primitive cycle. -/
theorem weight_formula (hw : ∀ i, 0 < i → 0 ≤ w i) (hk : 0 < k) (h : Pairing w k)
    (hn : 0 < n) : w n = harmonicWeights k (w k / k) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_trichotomy n k with hlt | rfl | hgt
    · rw [below_eq_zero hw h hn hlt, harmonicWeights,
        if_neg (Nat.not_dvd_of_pos_of_lt hn hlt)]
    · rw [harmonicWeights, if_pos (dvd_refl _), mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hgt.le
      rw [add_comm] at hr
      subst n
      have hr : 0 < r := by omega
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.ne' : (r : ℝ) ≠ 0)
      rw [sub_eq_zero.mp (h.opposite r hr), ih r (by omega) hr]
      simp only [harmonicWeights, Nat.dvd_add_self_right]
      split_ifs <;> ring

theorem dvd_of_active (hw : ∀ i, 0 < i → 0 ≤ w i) (hk : 0 < k) (h : Pairing w k)
    (hn : 0 < n) (ha : w n ≠ 0) : k ∣ n := by
  by_contra hd
  exact ha (by rw [weight_formula hw hk h hn, harmonicWeights, if_neg hd])

/-- A single active mode forces strictly positive weight at the harmonic. -/
theorem harmonic_pos (hw : ∀ i, 0 < i → 0 ≤ w i) (hk : 0 < k) (h : Pairing w k)
    (hn : 0 < n) (ha : w n ≠ 0) : 0 < w k := by
  refine lt_of_le_of_ne (hw k hk) ?_
  intro hz
  apply ha
  rw [weight_formula hw hk h hn, harmonicWeights, if_pos (dvd_of_active hw hk h hn ha),
    ← hz, zero_div, mul_zero]

/-- For a nonzero response, the active positive indices are exactly
the positive multiples of the harmonic. -/
theorem active_iff_dvd (hw : ∀ i, 0 < i → 0 ≤ w i) (hk : 0 < k) (h : Pairing w k)
    (hn : 0 < n) (ha : w n ≠ 0) (hj : 0 < j) : w j ≠ 0 ↔ k ∣ j := by
  refine ⟨dvd_of_active hw hk h hj, fun hd => ?_⟩
  rw [weight_formula hw hk h hj, harmonicWeights, if_pos hd]
  exact (mul_pos (Nat.cast_pos.mpr hj)
    (div_pos (harmonic_pos hw hk h hn ha) (Nat.cast_pos.mpr hk))).ne'

/-- With nonzero response, two allowed positive harmonics must coincide. -/
theorem unique_harmonic (hw : ∀ i, 0 < i → 0 ≤ w i) (hk : 0 < k) (hj : 0 < j)
    (h : Pairing w k) (g : Pairing w j) (hn : 0 < n) (ha : w n ≠ 0) : k = j :=
  Nat.dvd_antisymm
    ((active_iff_dvd hw hk h hn ha hj).mp (harmonic_pos hw hj g hn ha).ne')
    ((active_iff_dvd hw hj g hn ha hk).mp (harmonic_pos hw hk h hn ha).ne')

/-- A primitive cycle permits only the first positive harmonic, and
the full positive spectrum is linear with strictly positive slope. -/
theorem primitive_rigidity (hw : ∀ i, 0 < i → 0 ≤ w i) (hp : Primitive w)
    (hk : 0 < k) (h : Pairing w k) :
    k = 1 ∧ 0 < w 1 ∧ ∀ n : ℕ, 0 < n → w n = (n : ℝ) * w 1 := by
  have he : k = 1 := by
    by_contra hne
    obtain ⟨m, hm, ha, hd⟩ := hp k (by omega)
    exact hd (dvd_of_active hw hk h hm ha)
  subst k
  obtain ⟨m, hm, ha, _⟩ := hp 2 (by decide)
  refine ⟨rfl, harmonic_pos hw hk h hm ha, ?_⟩
  intro i hi
  simpa [harmonicWeights] using weight_formula hw hk h hi

/-- Every such spectrum satisfies both signed equations. -/
theorem harmonicWeights_pairing (k : ℕ) (c : ℝ) : Pairing (harmonicWeights k c) k := by
  constructor
  · intro n m hn hm he
    have h₁ : ¬k ∣ n := Nat.not_dvd_of_pos_of_lt hn (by omega)
    have h₂ : ¬k ∣ m := Nat.not_dvd_of_pos_of_lt hm (by omega)
    simp [harmonicWeights, h₁, h₂]
  · intro n _
    simp only [harmonicWeights, Nat.dvd_add_self_right]
    split_ifs <;> ring

/-- For every higher harmonic, a nonzero nonnegative spectrum satisfies
the pairing equations as soon as primitivity is dropped. -/
theorem nonprimitive_example (hk : 1 < k) {c : ℝ} (hc : 0 < c) :
    Pairing (harmonicWeights k c) k ∧ (∀ i, 0 ≤ harmonicWeights k c i) ∧
    0 < harmonicWeights k c k ∧ ¬Primitive (harmonicWeights k c) := by
  refine ⟨harmonicWeights_pairing _ _, ?_, ?_, ?_⟩
  · intro i
    unfold harmonicWeights
    split
    · exact mul_nonneg (Nat.cast_nonneg _) hc.le
    · exact le_rfl
  · rw [harmonicWeights, if_pos (dvd_refl _)]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) hc
  · intro hp
    obtain ⟨i, _, hi, hd⟩ := hp k hk
    exact hi (if_neg hd)

end Distinctions.Observer.Pace
