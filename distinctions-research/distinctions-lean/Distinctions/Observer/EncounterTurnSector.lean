module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Phase identities for homogeneous and scheduled turns

At the scalar level a sector supplies a real part x and imaginary
part v subject to one linear and one quadratic constraint. In the
four-sector calculation the balance condition applies only in mean.
The weights and the individual sector constraints are inputs.
-/

namespace Distinctions.Observer.EncounterTurn

theorem phase {w k x v : ℝ} (hx : x = 1-w-2*k) (hn : x^2+v^2 = 1-w) :
    v^2 = w + 4*k - (w + 2*k)^2 := by
  rw [hx] at hn
  linarith

theorem balanced {w k x v : ℝ} (hx : x = 1-w-2*k) (hn : x^2+v^2 = 1-w)
    (hk : k = w/2) : v^2 = w*(3-4*w) := by
  rw [phase hx hn, hk]
  ring

theorem nonzero {w k x v : ℝ} (hx : x = 1-w-2*k) (hn : x^2+v^2 = 1-w)
    (hk : k = w/2) (hw : 0 < w) (hu : w < 3/4) : v ≠ 0 := by
  have h := mul_pos hw (show 0 < 3-4*w by linarith)
  rw [← balanced hx hn hk] at h
  exact fun hv => by simp [hv] at h

abbrev Sector := Fin 4 → ℝ

noncomputable def mean (z : Sector) : ℝ := (z 0 + 4*z 1 + 3*z 2 + z 3)/9

def weights (w : ℝ) : Sector := ![w, 0, 0, 0]

theorem scheduled (w : ℝ) (k v : Sector)
    (hv : ∀ i, v i ^ 2 = weights w i + 4*k i - (weights w i + 2*k i)^2)
    (hk : mean k = w/18) :
    mean (fun i => v i ^ 2) =
      w/3 - mean (fun i => (weights w i + 2*k i)^2) := by
  unfold mean at *
  simp only [hv]
  simp [weights]
  linarith

theorem scheduled_of_constraints (w : ℝ) (k x v : Sector)
    (hx : ∀ i, x i = 1 - weights w i - 2*k i)
    (hn : ∀ i, x i ^ 2 + v i ^ 2 = 1 - weights w i) (hk : mean k = w/18) :
    mean (fun i => v i ^ 2) =
      w/3 - mean (fun i => (weights w i + 2*k i)^2) :=
  scheduled w k v (fun i => phase (hx i) (hn i)) hk

/-- Zero signed mean can coexist with a strictly positive second moment. -/
theorem cancellation (s : ℝ) :
    mean ![0, s, -s, -s] = 0 ∧ mean (fun i => (![0, s, -s, -s] i)^2) = 8*s^2/9 := by
  constructor <;> simp [mean] <;> ring

end Distinctions.Observer.EncounterTurn
