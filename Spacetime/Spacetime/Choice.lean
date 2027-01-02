module

public import Spacetime.Symmetry

@[expose] public section

namespace Next
variable {I A B : Type} [DecidableEq I]
open Closure.Anonymous
def respects (x : I → A) (y : I → B) : Prop :=
  ∀ i j, x i = x j → ∀ u v, y u = y v ↔ y (tau i j u) = y (tau i j v)
theorem no_outsider {x y : I → A} (h : respects x y)
    (i j k : I) (diff : x i ≠ x j) (same : x i = x k)
    (leftNew : y i = x j) (rightNew : y j = x i)
    (outside : y k = x k) : False := by
  have ji : j ≠ i := fun e => diff (congrArg x e.symm)
  have jk : j ≠ k := fun e => diff (same.trans (congrArg x e.symm))
  have u := h i k same i j
  have v : tau i k j = j := by simp [tau,ji,jk]
  rw [left,v,leftNew,rightNew,outside,← same] at u
  exact diff (u.mpr rfl).symm

/-- A single exchange respecting the input symmetries of all comparisons
cannot change the partition, for any number of unchanged outsiders. -/
theorem single_step {x y : I → A} (h : respects x y)
    (a b : A) (ab : a ≠ b) (i j : I)
    (hi : x i = a) (hj : x j = b) (ui : y i = b) (uj : y j = a)
    (rule : ∀ k, y k = x k ∨ (x k = a ∧ y k = b) ∨ (x k = b ∧ y k = a))
    (u v : I) : y u = y v ↔ x u = x v := by
  have rest (k : I) (r : y k = x k) : x k ≠ a ∧ x k ≠ b := by
    constructor
    · intro e
      apply no_outsider h i j k <;> grind
    · intro e
      apply no_outsider h j i k <;> grind
  have m := rule u
  have n := rule v
  have r := rest u
  have s := rest v
  grind

omit [DecidableEq I] in
/-- If each site ever appears alone, a symmetry of the full predictive
state fixes all sites. The step need not be invertible. -/
theorem free_state {X : Type} (step : X → X) (act : X → X)
    (g : I → I) (solo : X → I → Prop)
    (comm : ∀ x, step (act x) = act (step x))
    (cov : ∀ x i, solo x i → solo (act x) (g i))
    (unique : ∀ x i j, solo x i → solo x j → i = j)
    (run : Nat → X) (succ : ∀ t, run (t+1) = step (run t))
    (full : ∀ i, ∃ t, solo (run t) i) (fix : act (run 0) = run 0) :
    ∀ i, g i = i := by
  have fixed (t : Nat) : act (run t) = run t := by
    induction t with
    | zero => exact fix
    | succ t ih => rw [succ,← comm,ih]
  intro i
  obtain ⟨t,h⟩ := full i
  have w := cov _ _ h
  rw [fixed] at w
  exact unique _ _ _ w h
#print axioms single_step
#print axioms free_state
end Next
