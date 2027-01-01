module

public import Distinctions.Observer.WitnessFormationOdd

@[expose] public section

/-!
# Every sign-changing orbit pays both ways

To force two walls per orbit it suffices that each orbit has a single
witness whose reading is changed by the half-turn. The rule can violate
oddness elsewhere. Even under full oddness this is stronger than the
uniform half-turn bound when some orbits are short.
-/
namespace Distinctions.Observer.WitnessFormation.Odd
open Function Finset

variable {A C : Type} {m : ℕ} (rule : (Fin m → A) → Bool)
    (I : A → A) (tag : Block A m → C)
    (same : ∀ x, tag (turn I x) = tag x)

include same

theorem repeat_tag (x : Block A m) (i : ℕ) : tag ((turn I)^[i] x) = tag x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', same, ih]

theorem crossing (x : Block A m) (s : Bool) (start : rule (headWindow x) = s)
    (stop : rule (headWindow (I ∘ x)) ≠ s) :
    ∃ y, tag y = tag x ∧ rule (headWindow y) = s ∧ wall rule y = 1 := by
  by_contra none
  have keep (j : ℕ) : rule (headWindow ((turn I)^[j] x)) = s := by
    induction j with
    | zero => exact start
    | succ j ih =>
      rw [iterate_succ_apply', slide]
      by_contra wrong
      apply none
      refine ⟨_,repeat_tag I tag same x j,ih,?_⟩
      rw [wall, if_neg (fun eq => wrong (eq.symm.trans ih))]
  apply stop
  rw [← half I x]
  exact keep _

theorem witness (undo : Involutive I) (s : Bool) (c : C)
    (anchor : ∃ x, tag x = c ∧ rule (headWindow x) ≠ rule (headWindow (I ∘ x))) :
    ∃ y, tag y = c ∧ rule (headWindow y) = s ∧ wall rule y = 1 := by
  obtain ⟨x,rfl,unlike⟩ := anchor
  by_cases a : rule (headWindow x) = s
  · exact crossing rule I tag same x s a (by rw [← a]; exact unlike.symm)
  have b : rule (headWindow (I ∘ x)) = s := by
    cases s <;> cases p : rule (headWindow x) <;>
      cases q : rule (headWindow (I ∘ x)) <;> simp_all
  have c : I ∘ (I ∘ x) = x := funext fun i => undo (x i)
  have h := crossing rule I tag same (I ∘ x) s b (by rw [c]; exact a)
  have v := repeat_tag I tag same x (m+1)
  rw [half] at v
  rw [v] at h
  exact h

/-- Take the labels to be the orbits themselves, or any coarser
classification admitting at least one changed reading per class. -/
theorem orbit_bound [Fintype A] [Fintype C] (undo : Involutive I)
    (anchor : ∀ c, ∃ x, tag x = c ∧ rule (headWindow x) ≠ rule (headWindow (I ∘ x))) :
    2 * Fintype.card C ≤ ∑ x, wall rule x := by
  classical
  let W := {x : Block A m // wall rule x = 1}
  have give (p : Bool × C) : ∃ w : W, (rule (headWindow w.val), tag w.val) = p := by
    obtain ⟨y,h,g,e⟩ := witness rule I tag same undo p.1 p.2 (anchor p.2)
    exact ⟨⟨y,e⟩,Prod.ext g h⟩
  let pick (p : Bool × C) := Classical.choose (give p)
  have inj : Injective pick := by
    apply LeftInverse.injective (g := fun w : W => (rule (headWindow w.val), tag w.val))
    exact fun p => Classical.choose_spec (give p)
  have lower := Fintype.card_le_of_injective pick inj
  rw [Fintype.card_prod, Fintype.card_bool] at lower
  have eq : Fintype.card W = ∑ x, wall rule x := by
    rw [show Fintype.card W = _ from Fintype.card_subtype (fun x => wall rule x = 1)]
    calc
      _ = ∑ _x ∈ univ.filter (fun x => wall rule x = 1), (1 : ℕ) := by simp
      _ = _ := by
        rw [sum_filter]
        exact sum_congr rfl fun _ _ => by unfold wall; split <;> simp
  exact lower.trans eq.le

theorem odd_orbits [Fintype A] [Fintype C] (undo : Involutive I)
    (onto : Surjective tag) (odd : OddRule rule I) :
    2 * Fintype.card C ≤ ∑ x, wall rule x := by
  apply orbit_bound rule I tag same undo
  intro c
  obtain ⟨x,rfl⟩ := onto c
  refine ⟨x,rfl,?_⟩
  change rule (headWindow x) ≠ rule (I ∘ headWindow x)
  rw [odd]
  cases rule (headWindow x) <;> decide

end Distinctions.Observer.WitnessFormation.Odd
