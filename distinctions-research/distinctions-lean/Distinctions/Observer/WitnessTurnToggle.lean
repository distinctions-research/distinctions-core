module

public import Distinctions.Observer.WitnessTurnScale

@[expose] public section

/-!
# A scalar perturbation at every failed scale

Each column trades one copy of the right polynomial for a copy of the
left polynomial. A fixed coefficient, read after shifting by the time,
turns all these equalities into one trajectory. Choose the coefficient
where the proposed corner identity fails.
-/

namespace Distinctions.Observer.WitnessTurn

open Polynomial
noncomputable section

def column (d j : ℕ) : Binary :=
  (1 + X) ^ j * (1 + X + X ^ 2) ^ (d - j)

def pulse (d N j t : ℕ) : ZMod 2 := (X ^ t * column d j).coeff N

/-- The perturbation has finite support in time, uniformly over the strip. -/
theorem pulse_quiet (d N j t : ℕ) (after : N < t) : pulse d N j t = 0 := by
  rw [pulse, coeff_X_pow_mul', if_neg (Nat.not_le.mpr after)]

theorem column_step {d j : ℕ} (hj : j < d) :
    (1 + X) * column d j = (1 + X + X ^ 2) * column d (j + 1) := by
  have gap : d - j = d - (j + 1) + 1 := by omega
  unfold column
  rw [gap, pow_succ _ j, pow_succ _ (d - (j + 1))]
  ring

/-- The same coefficient works across all columns and all times. -/
theorem pulse_step (d N j : ℕ) (hj : j < d) (t : ℕ) :
    pulse d N j t + pulse d N j (t + 1) =
      pulse d N (j + 1) t + pulse d N (j + 1) (t + 1) + pulse d N (j + 1) (t + 2) := by
  have shifted : X ^ t * column d j + X ^ (t + 1) * column d j =
      X ^ t * column d (j + 1) + X ^ (t + 1) * column d (j + 1) +
        X ^ (t + 2) * column d (j + 1) := by
    calc
      _ = X ^ t * ((1 + X) * column d j) := by rw [pow_succ]; ring
      _ = X ^ t * ((1 + X + X ^ 2) * column d (j + 1)) := by rw [column_step hj]
      _ = _ := by rw [pow_succ _ t, pow_add _ t 2]; ring
  unfold pulse
  rw [← coeff_add, shifted, coeff_add, coeff_add]

theorem separating_pulse (d : ℕ) (fails : ¬ Closes d) :
    ∃ N, pulse d N d (2*d+d) + pulse d N 0 (2*d) + (pulse d N 0 0 + pulse d N d 0) = 1 := by
  have different : ∃ N, pulse d N 0 0 + pulse d N 0 (2*d) ≠
      pulse d N d 0 + pulse d N d (2*d+d) := by
    by_contra! h
    apply fails
    unfold Closes
    apply Polynomial.ext
    intro N
    rw [show 3*d = 2*d+d by omega, add_mul, one_mul, add_mul, one_mul, coeff_add, coeff_add]
    simpa only [pulse, column, pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, mul_one] using h N
  obtain ⟨N, h⟩ := different
  have flip : ∀ a b c e : ZMod 2, a + b ≠ c + e → e + b + (a + c) = 1 := by decide
  exact ⟨N, flip _ _ _ _ h⟩

/-- The algebraic obstruction is attained by an explicit scalar trajectory. -/
theorem scalar_toggle (d : ℕ) (pos : 0 < d) (bad : ¬ ∃ k : ℕ, d = 2 ^ k) :
    ∃ f : ℕ → ℕ → ZMod 2,
      (∀ j, j < d → ∀ t, f j t + f j (t+1) =
        f (j+1) t + f (j+1) (t+1) + f (j+1) (t+2)) ∧
      f d (2*d+d) + f 0 (2*d) + (f 0 0 + f d 0) = 1 := by
  obtain ⟨N, hit⟩ := separating_pulse d (fun h => bad ((scalar_scale d pos).mp h))
  exact ⟨pulse d N, pulse_step d N, hit⟩

end
end Distinctions.Observer.WitnessTurn
