module

public import Distinctions.Observer.WitnessTurnJob
public import Distinctions.Observer.WitnessTurnToggle
public import Distinctions.Observer.WitnessTurnLift
public import Distinctions.Observer.WitnessTurnPopulation

@[expose] public section

/-!
# Restoration on qualifying routes

This is a count on the finite set of distinct legal patches. Interpreting
a ratio requires a positive denominator. Transferring this count to a
particular physical launch also requires its induced measure.
-/
namespace Distinctions.Observer.WitnessTurn.Route
def Dyadic (d : ℕ) := ∃ n : ℕ, d = 2^(n+1)

theorem toggle_exists (d : ℕ) (pos : 0 < d) (off : ¬ Dyadic d) :
    ∃ (v : Patch) (u : ℕ → ℕ → Color), Wired v u d ∧ Invisible v d ∧ word v d = 3 := by
  by_cases h : d = 1
  · subst d
    exact ⟨_,_,short_perturbation⟩
  have bad : ¬ ∃ k : ℕ, d = 2^k := by
    rintro ⟨k,e⟩
    cases k with
    | zero => exact h e
    | succ k => exact off ⟨k,e⟩
  obtain ⟨f,law,odd⟩ := scalar_toggle d pos bad
  exact ⟨_,_,lift_patch d f law odd⟩

/-- Every qualifying route closes at a doubling scale. At any other
positive span the number of successes equals the number of failures. -/
theorem scale_law (d : ℕ) (pos : 0 < d) :
    (Dyadic d → ∀ x, restored (population d) d x) ∧
    (¬ Dyadic d → 2 * Fintype.card {x // restored (population d) d x} =
      Fintype.card (OnRoute (population d) d)) := by
  constructor
  · rintro ⟨n,e⟩ x
    obtain ⟨u,w⟩ := x.val.property.1
    exact Echo.zero_word w n e
  · intro off
    obtain ⟨_,_,w,i,b⟩ := toggle_exists d pos off
    exact population_half w i b

end Distinctions.Observer.WitnessTurn.Route
