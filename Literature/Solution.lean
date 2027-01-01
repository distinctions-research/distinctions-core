module

public import Lexicode

@[expose] public section

namespace Lexicode

variable {p : Nat}

/-- The set s is obtained from t by replacing y with the smaller label x. -/
def smallerNeighbor (s t : Board p) : Prop :=
  ∃ x y : Word p, x.label < y.label ∧
    s.atWord x = true ∧ t.atWord x = false ∧
    s.atWord y = false ∧ t.atWord y = true ∧
    ∀ z, z ≠ x → z ≠ y → s.atWord z = t.atWord z

/-- The greedy rule on r-subsets. Keep a set exactly when it has the
specified size and no previously kept neighbor. -/
def FirstFit (r : Nat) (keep : Board p → Prop) : Prop :=
  ∀ s, keep s ↔ s.size = r ∧ ¬ ∃ t, smallerNeighbor t s ∧ keep t

open Classical in
/-- Cardinality of the family selected by keep. -/
noncomputable def familySize (keep : Board p → Prop) : Nat :=
  boards p (fun s => if keep s then 1 else 0)

/-- On (k − 1)-subsets of 2k positions, the greedy family exists, is unique,
has size Catalan(k)/2 and is intersecting, including the first case k = 2. -/
theorem numbered_first_fit (n : Nat) :
    ∃ keep : Board (n+2) → Prop,
      FirstFit (k n - 1) keep ∧
      (∀ other, FirstFit (k n - 1) other → other = keep) ∧
      2 * familySize keep = catalan (k n) ∧
      ∀ s t, keep s → keep t → ∃ w, s.atWord w = true ∧ t.atWord w = true := by
  let chosen : Board (n+2) → Prop := fun s => s.size = k n - 1 ∧ greedy s
  have rule : FirstFit (k n - 1) chosen := by
    intro s
    unfold chosen
    apply and_congr_right
    intro hs
    rw [greedy_rule]
    apply not_congr
    apply exists_congr
    intro t
    rw [show smallerNeighbor t s ↔ Earlier t s from earlier_iff.symm]
    exact and_congr_right fun e => (and_iff_right (e.size.trans hs)).symm
  refine ⟨chosen, rule, ?_, ?_, ?_⟩
  · intro other h
    have agree (fuel : Nat) (s : Board (n+2)) (bound : s.weight < fuel) :
        other s ↔ chosen s := by
      induction fuel generalizing s with
      | zero => omega
      | succ fuel ih =>
        rw [h, rule]
        apply and_congr_right
        intro _
        apply not_congr
        apply exists_congr
        intro t
        apply and_congr_right
        intro e
        have lt := (earlier_iff.mpr (show smallerNeighbor t s from e)).weight
        exact ih t (by omega)
    exact funext fun s => propext (agree _ s (Nat.lt_succ_self _))
  · have eq : familySize chosen = greedyCount (n+2) (k n - 1) := by
      unfold familySize greedyCount chosen
      apply congrArg (boards (n+2))
      funext s
      split
      · next h => rw [ite_eq_left h.1, ite_eq_left h.2]
      · next h =>
          split
          · next hs => rw [ite_eq_right (fun hg => h ⟨hs, hg⟩)]
          · rfl
    rw [eq]
    exact (jorgensen_4_15 n).1
  · intro s t hs ht
    exact (jorgensen_4_15 n).2 s t hs.1 ht.1 hs.2 ht.2

end Lexicode
