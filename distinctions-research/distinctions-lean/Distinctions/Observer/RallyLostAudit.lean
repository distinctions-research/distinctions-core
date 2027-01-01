module

public import Distinctions.Observer.RallyLostThird
public import Distinctions.Observer.RallyLostReverse

@[expose] public section

/-!
# Absolute marks and nonempty conditioning

Close the finite census under the low-bit symmetry. Exhibit a first
full return at every positive length using just two flank pairs.
-/

namespace Distinctions.Observer.Lost.Gas

local infixl:65 " ⊞ " => add

theorem score_rename (a x : State) : score (rename a) (rename x) = score a x := by
  have injective : ∀ u v : Mark, (u ⊞ 1 = v ⊞ 1) ↔ u = v := by decide
  have stable : ∀ u : Mark, low (u ⊞ 1) = low u := by decide
  simp only [score,rename,injective,stable]

theorem last_rename (a x : State) : last (rename a) (rename x) = last a x := by
  have same : finish (rename x) = finish x := by rw [finish,rename_center]; rfl
  simp only [last,same,rename_meet,rename_step,score_rename]

theorem branch_rename (x : State) (p q : State → Scores) (h : ∀ y, p (rename y) = q y) :
    branch (rename x) p = branch x q := by
  simp only [branch,rename_meet,rename_step,h]

theorem after_rename (g a : Mark) : afterThree g (a ⊞ 1) = afterThree g a := by
  simp only [afterThree,← rename_start]
  apply branch_rename
  intro y
  exact branch_rename y _ _ (last_rename _)

/-- Count all four starts, grouped in low-bit pairs. -/
def allStarts (g : Mark) :=
  pool (pool (afterThree g 0) (afterThree g 2)) (pool (afterThree g 1) (afterThree g 3))

theorem twice_census (g : Mark) : allStarts g = pool (census g) (census g) := by
  change pool (census g) (pool (afterThree g (0 ⊞ 1)) (afterThree g (2 ⊞ 1))) = _
  rw [after_rename,after_rename]
  rfl

theorem all_marks :
    allStarts 1 = ⟨24,24,16,0⟩ ∧ allStarts 2 = ⟨24,24,4,4⟩ := by
  rw [twice_census,twice_census,sample_one,sample_alpha]
  exact ⟨rfl,rfl⟩

def other (g : Mark) : Flanks := if g = 1 then (2,2) else (1,1)

theorem excursion : ∀ g a : Mark, g = 1 ∨ g = 2 →
    let x := start g a
    let y := step x (other g)
    meet x (g,g) ∧ step x (g,g) = x ∧ meet x (other g) ∧ y ≠ x ∧
    meet y (g,g) ∧ step y (g,g) = y ∧ meet y (other g) ∧ step y (other g) = x := by decide

/-- Use the other active difference on both flanks, wait n rounds at
the displaced state, then use the same difference to come back. -/
theorem first_possible (g : Mark) (active : g = 1 ∨ g = 2) (a : Mark)
    (first : Bool) (n : ℕ) : 0 < fullCount g a first (n+1) := by
  let x := start g a
  let y := step x (other g)
  obtain ⟨m,r,out,away,hold,fixed,back,home⟩ := excursion g a active
  have ok : guard first x y := fun _ => away
  have wait (k : ℕ) :
      Walk (guard first x) y (List.replicate k (g,g) ++ [other g]) x := by
    induction k with
    | zero =>
      have w := Walk.one (P := guard first x) back
      rw [home] at w
      exact w
    | succ k ih =>
      have w := Walk.one (P := guard first x) hold
      rw [fixed] at w
      rw [List.replicate_succ]
      exact w.join ok ih
  apply Fintype.card_pos_iff.mpr
  cases n with
  | zero =>
    have w := Walk.one (P := guard first x) m
    rw [r] at w
    exact ⟨⟨⟨[(g,g)],rfl⟩,w⟩⟩
  | succ k =>
    have w := (Walk.one (P := guard first x) out).join ok (wait k)
    exact ⟨⟨⟨[other g] ++ (List.replicate k (g,g) ++ [other g]), by simp⟩,w⟩⟩

end Distinctions.Observer.Lost.Gas
