module

public import Distinctions.Observer.EncounterRecoil
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The central block of kicks must vanish

A width is certified by the endpoint contribution being at most
one eighth after that many steps. This avoids logarithms at zero.
-/

namespace Distinctions.Observer.EncounterRecoil

def Width (r a : ℝ) (k : ℕ) := a*r^k ≤ 1/8

theorem zero_width (r : ℝ) : Width r 0 0 := by norm_num [Width]

variable {n i o : ℕ} {b : ℤ → ℤ} {q : ℕ → ℤ} {a c r : ℝ}

theorem vanish (p : Path n b q a c) (pos : 0 ≤ r) (small : r ≤ 1) (hr : 4*r = 1+r^2)
    (hi : Width r a i) (ho : Width r c o) (t : ℕ) (lo : i ≤ t) (up : t+o ≤ n+1) :
    b (t-1 : ℤ) = 0 := by
  have u := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos small lo)
    ((abs_nonneg _).trans p.left)).trans hi
  have v := (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one pos small (show o ≤ n+1-t by omega))
    ((abs_nonneg _).trans p.right)).trans ho
  have s := estimate p pos hr t (by omega)
  unfold barrier at s
  have z : |b (t-1 : ℤ)| < 1 := by
    exact_mod_cast (show |(b (t-1 : ℤ) : ℝ)| < 1 by linarith)
  have := abs_lt.mp z
  omega

theorem quiet (p : Path n b q a c) (pos : 0 ≤ r) (small : r ≤ 1) (hr : 4*r = 1+r^2)
    (hi : Width r a i) (ho : Width r c o) (j : ℕ) (lo : i ≤ j) (up : j+o < n) :
    q j = 0 := by
  have z := vanish p pos small hr hi ho
  have e := p.motion j (by omega)
  have m := z (j+1) (by omega) (by omega)
  have d := z (j+2) (by omega) (by omega)
  rw [show ((j+1:ℕ) : ℤ)-1 = j by omega] at m
  rw [show ((j+2:ℕ) : ℤ)-1 = j+1 by omega] at d
  rw [m,z j lo (by omega),d] at e
  omega

theorem balanced (p : Path n b q a c) (pos : 0 ≤ r) (small : r ≤ 1) (hr : 4*r = 1+r^2)
    (hi : Width r a i) (ho : Width r c o) (h : ∀ j < n, q j ≠ 0) : n ≤ i+o := by
  by_contra! hlong
  exact h i (by omega) (quiet p pos small hr hi ho i le_rfl hlong)

theorem decay : 0 ≤ 2-Real.sqrt 3 ∧ 2-Real.sqrt 3 ≤ 1 ∧
    4*(2-Real.sqrt 3) = 1+(2-Real.sqrt 3)^2 := by
  have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  refine ⟨?_,?_,?_⟩ <;> nlinarith [Real.sqrt_nonneg 3]

theorem zero_ends (p : Path n b q 0 0) (j : ℕ) (h : j < n) : q j = 0 :=
  quiet p decay.1 decay.2.1 decay.2.2 (zero_width _) (zero_width _) j (Nat.zero_le _) h

end Distinctions.Observer.EncounterRecoil
