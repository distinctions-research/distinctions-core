module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer recoil with two bounded ends

The comparison sequence uses t = j+1. The two boundary values
of the physical variable are b(-1) and b(N), including N = 0.
-/

namespace Distinctions.Observer.EncounterRecoil
open Finset

theorem maximum {n : ℕ} (f : ℕ → ℝ) (left : f 0 ≤ 0) (right : f (n+1) ≤ 0)
    (step : ∀ j < n, 4*f (j+1) ≤ f j + f (j+2)) (t : ℕ) (ht : t ≤ n+1) :
    f t ≤ 0 := by
  obtain ⟨k,hk,top⟩ := exists_max_image (range (n+2)) f
    ⟨0,mem_range.mpr (by omega)⟩
  apply (top t (mem_range.mpr (by omega))).trans
  replace hk := mem_range.mp hk
  cases k with
  | zero => exact left
  | succ j =>
    by_cases endpt : j = n
    · rwa [endpt]
    have lo := top j (mem_range.mpr (by omega))
    have hi := top (j+2) (mem_range.mpr (by omega))
    linarith only [step j (by omega),lo,hi]

noncomputable def barrier (n : ℕ) (r a c : ℝ) (t : ℕ) :=
  1/2 + a*r^t + c*r^(n+1-t)

theorem interior {n j : ℕ} (hj : j < n) {r : ℝ} (hr : 4*r = 1+r^2) (a c : ℝ) :
    4 * barrier n r a c (j+1) = barrier n r a c j + barrier n r a c (j+2) + 1 := by
  let k := n+1-(j+2)
  have step (p : ℕ) : 4*r^(p+1) = r^p + r^(p+2) := by
    rw [pow_succ,pow_add]
    calc
      _ = r^p*(4*r) := by ring
      _ = _ := by rw [hr]; ring
  unfold barrier
  rw [show n+1-(j+1) = k+1 by unfold k; omega,
      show n+1-j = k+2 by unfold k; omega]
  change 4*(1/2+a*r^(j+1)+c*r^(k+1)) = 1/2+a*r^j+c*r^(k+2) +
    (1/2+a*r^(j+2)+c*r^k)+1
  linarith only [congrArg (a * ·) (step j),congrArg (c * ·) (step k)]

structure Path (n : ℕ) (b : ℤ → ℤ) (q : ℕ → ℤ) (a c : ℝ) : Prop where
  left : |(b (-1) : ℝ)| ≤ a
  right : |(b n : ℝ)| ≤ c
  kick : ∀ j < n, |q j| ≤ 1
  motion : ∀ j < n, 4*b j - b (j-1 : ℤ) - b (j+1 : ℤ) = -q j

variable {n : ℕ} {b : ℤ → ℤ} {q : ℕ → ℤ} {a c r : ℝ}

theorem estimate (p : Path n b q a c) (pos : 0 ≤ r) (hr : 4*r = 1+r^2)
    (t : ℕ) (ht : t ≤ n+1) :
    |(b (t-1 : ℤ) : ℝ)| ≤ barrier n r a c t := by
  let f (i : ℕ) := |(b (i-1 : ℤ) : ℝ)| - barrier n r a c i
  have ha := (abs_nonneg _).trans p.left
  have hc := (abs_nonneg _).trans p.right
  apply sub_nonpos.mp
  refine maximum f ?_ ?_ ?_ t ht
  · simp only [f,barrier,Nat.cast_zero,zero_sub,pow_zero,mul_one]
    linarith [p.left,mul_nonneg hc (pow_nonneg pos (n+1-0))]
  · simp only [f,barrier,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
      Nat.sub_self,pow_zero,mul_one]
    linarith [p.right,mul_nonneg ha (pow_nonneg pos (n+1))]
  · intro j hj
    have eq : 4*|b j| ≤ |b (j-1 : ℤ)| + |b (j+1 : ℤ)| + 1 := by
      have e := p.motion j hj
      have k := abs_le.mp (p.kick j hj)
      have l := abs_le.mp (le_refl |b (j-1 : ℤ)|)
      have u := abs_le.mp (le_refl |b (j+1 : ℤ)|)
      rcases le_total 0 (b j) with h|h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    have g : 4*|(b j : ℝ)| ≤ |(b (j-1 : ℤ) : ℝ)| + |(b (j+1 : ℤ) : ℝ)| + 1 := by
      exact_mod_cast eq
    unfold f
    rw [show ((j+1:ℕ) : ℤ)-1 = j by omega,show ((j+2:ℕ) : ℤ)-1 = j+1 by omega]
    linarith only [g,interior hj hr a c]

end Distinctions.Observer.EncounterRecoil
