module

public import Winners
public import Rate

@[expose] public section

/-!
The first critical exponent in the plane for 2q+1 unit vectors.
See Basic.lean for all definitions. The first theorem gives strict
increase on q ≥ 1. The second records both clauses of Conjecture 3.3
in arXiv:2212.04444. Rate.lean strengthens the second clause.
-/

namespace Distinctions
open Filter Topology

theorem critical_strictMono : StrictMonoOn critical (Set.Ici 1) := by
  have step (j : ℕ) (hj : 1 ≤ j) : critical j < critical (j+1) := by
    by_cases h : j = 1
    · subst j
      exact critical_one_lt.trans_le critical_two_ge
    · simpa using critical_step (j+1) (by omega)
  intro i hi j _ hij
  change 1 ≤ i at hi
  induction j, hij using Nat.le_induction with
  | base => exact step i hi
  | succ j hij ih => exact (ih (show 1 ≤ j by omega)).trans (step j (by omega))

theorem ben_av_conjecture_3_3 :
    StrictMonoOn critical (Set.Ici 1) ∧ Tendsto critical atTop (𝓝 2) :=
  ⟨critical_strictMono, critical_tendsto_two⟩

end Distinctions
