module

public import Distinctions.Cones.Direction
public import Distinctions.Cones.Relay

@[expose] public section

/-!
# Sharp relay profile for AND lifts

A coherent AND lift has diagonal blocks at 00, 01, 10 and an
antidiagonal block at 11, with arbitrary phases. The coefficient is
defined by the target-state optimization in §3. The chain result uses
the multiplicative cut model from Relay.
-/

noncomputable section
namespace Distinctions.Cones
open Matrix FiniteMatrixQuantum

def DiagonalPhase (U : Qubit) : Prop :=
  U 0 1 = 0 ∧ U 1 0 = 0 ∧ ‖U 0 0‖ = 1 ∧ ‖U 1 1‖ = 1

def FlipPhase (U : Qubit) : Prop :=
  U 0 0 = 0 ∧ U 1 1 = 0 ∧ ‖U 0 1‖ = 1 ∧ ‖U 1 0‖ = 1

def Lift (A : Blocks) : Prop :=
  DiagonalPhase (A 0 0) ∧ DiagonalPhase (A 0 1) ∧
  DiagonalPhase (A 1 0) ∧ FlipPhase (A 1 1)

theorem directional_lift : Lift directional := by
  simp [Lift, DiagonalPhase, FlipPhase, directional, Z, X, one_apply]

theorem reverse_lift {A : Blocks} (h : Lift A) : Lift (backwards A) :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

theorem half_mem {A : Blocks} (h : Lift A) : 1/2 ∈ values A := by
  refine ⟨zeroState, zero_density, ?_⟩
  simp only [coefficient, trace, Fin.sum_univ_two, diag_apply, mul_apply, difference, sub_apply, conjTranspose_apply]
  simp [zeroState,
    h.1.2.1, h.2.2.1.2.1, h.2.2.2.1, norm_mul, h.1.2.2.1, h.2.1.2.2.1]

/-- All relay optima, allowing a different calibrated lift on each link. -/
def optima (h T : ℕ) : Set ℝ :=
  {r | ∃ (A : Fin h → Blocks) (c : Fin h → ℝ),
    (∀ i, Lift (A i) ∧ IsGreatest (values (A i)) (c i)) ∧ IsGreatest (distances T c) r}

variable {h T : ℕ}

theorem directional_forward (ht : h ≤ T) :
    (∀ _ : Fin h, IsGreatest (values directional) 1) ∧
    IsGreatest (distances T (fun _ : Fin h => 1)) 1 :=
  ⟨fun _ => forward_exact, by simpa using relay_exact ht (r := 1) zero_le_one le_rfl⟩

theorem directional_backward (ht : h ≤ T) :
    (∀ _ : Fin h, IsGreatest (values (backwards directional)) (1/2)) ∧
    IsGreatest (distances T (fun _ : Fin h => 1/2)) ((1/2)^(2*h-T)) :=
  ⟨fun _ => backward_exact, relay_exact ht (by norm_num) (by norm_num)⟩

theorem sharp_profile (ht : h ≤ T) :
    IsLeast (optima h T) ((1/2 : ℝ)^(2*h-T)) := by
  constructor
  · exact ⟨fun _ => backwards directional, fun _ => 1/2, fun _ =>
      ⟨reverse_lift directional_lift, backward_exact⟩, (directional_backward ht).2⟩
  · rintro r ⟨A,c,hc,hr⟩
    obtain ⟨s, hs, hle⟩ := relay_floor ht (c := c) (fun i => (hc i).2.2 (half_mem (hc i).1))
    exact hle.trans (hr.2 hs)

theorem first_arrival (h : ℕ) : IsLeast (optima h h) ((1/2 : ℝ)^h) := by
  simpa only [show 2*h-h = h by omega] using sharp_profile (le_refl h)

theorem backward_certainty (ht : h ≤ T) :
    1 ∈ distances T (fun _ : Fin h => 1/2) ↔ 2*h ≤ T := by
  have hmax := (directional_backward ht).2
  constructor
  · intro h1
    by_contra hn
    have hlt : (1/2:ℝ)^(2*h-T) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact (not_lt.mpr (hmax.2 h1)) hlt
  · intro hd
    simpa [Nat.sub_eq_zero_of_le hd] using hmax.1

end Distinctions.Cones
