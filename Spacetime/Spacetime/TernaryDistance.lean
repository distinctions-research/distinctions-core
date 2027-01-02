module
public import Spacetime.ContactDistance
public import Spacetime.LoopBit

/-!
# Ternary wires realize the contact metric

A productive pair obeys the braid relation. Commuting with both
participants precludes a new permission. Conversely, when only the
helper interacts with a third operation, conjugation activates that
operation. Both statements follow from ordinary equality of maps.
-/

@[expose] public section
namespace TernaryDistance
open ContactDistance LoopBit
variable {V I X : Type}

theorem idle_iff {x y : X → X} (hy : Function.Involutive y) :
    ¬ active x y ↔ ∀ v, y (x v) = x (y v) := by
  rw [active, not_not]
  constructor
  · intro h v
    simpa only [carry,hy v] using congrFun h (y v)
  · intro h
    funext v
    simp only [carry, h, hy v]

theorem reverse {x y : X → X} (hx : Function.Involutive x) (hy : Function.Involutive y)
    (h : active x y) : active y x := by
  by_contra no
  exact (idle_iff hy).mpr (fun v => ((idle_iff hx).mp no v).symm) h

theorem old_link {x y z : X → X} (hz : Function.Involutive z) (h : active (carry x y) z) :
    active x z ∨ active y z := by
  by_contra no
  obtain ⟨a,b⟩ := not_or.mp no
  have h₁ := (idle_iff hz).mp a
  have h₂ := (idle_iff hz).mp b
  apply (idle_iff hz).mpr _ h
  intro v
  simp only [carry,h₁,h₂]

variable [DecidableEq V]
abbrev Op (V : Type) := V × ZMod 3 → V × ZMod 3
def Letter (x : Op V) := ∃ a b r, a ≠ b ∧ x = wire a b r

def Braid (x y : Op V) := active x y →
  Letter (carry x y) ∧ carry x y = carry y x

theorem braid_joint {a b c : V} (hab : a ≠ b) (hbc : b ≠ c)
    (r s : ZMod 3) : Braid (wire a b r) (wire b c s) := by
  intro _
  by_cases hac : a = c
  · subst c
    rw [LoopBit.flip hbc,parallel hab,parallel hab]
    exact ⟨⟨a,b,_,hab,rfl⟩,congrArg (wire a b)
      ((by decide : ∀ u v : ZMod 3, v+v-u = u+u-v) r (-s))⟩
  · rw [slide hab hbc hac, LoopBit.flip hbc, LoopBit.flip hab,
        slide hbc.symm hab.symm (Ne.symm hac), LoopBit.flip (Ne.symm hac), neg_add_rev, neg_neg, neg_neg]
    exact ⟨⟨a,c,_,hac,rfl⟩,rfl⟩

theorem braid {x y : Op V} (hx : Letter x) (hy : Letter y) : Braid x y := by
  obtain ⟨a,b,r,hab,rfl⟩ := hx
  obtain ⟨c,d,s,hcd,rfl⟩ := hy
  by_cases hbc : b = c
  · subst c
    exact braid_joint hab hcd r s
  by_cases hbd : b = d
  · subst d
    rw [LoopBit.flip hcd]
    exact braid_joint hab hcd.symm r _
  by_cases hac : a = c
  · subst c
    rw [LoopBit.flip hab]
    exact braid_joint hab.symm hcd _ _
  by_cases had : a = d
  · subst d
    rw [LoopBit.flip hab,LoopBit.flip hcd]
    exact braid_joint hab.symm hcd.symm _ _
  intro h
  exfalso
  apply (idle_iff (involutive _ _ _ hcd)).mpr _ h
  rintro ⟨v,t⟩
  simp only [wire]
  grind

theorem letter_inv {x : Op V} (hx : Letter x) : Function.Involutive x := by
  obtain ⟨a,b,r,hab,rfl⟩ := hx
  exact involutive _ _ _ hab

theorem stays_letter {x y : Op V} (hx : Letter x) (hy : Letter y) :
    Letter (carry x y) := by
  by_cases h : active x y
  · exact (braid hx hy h).1
  · rwa [show carry x y = x from not_not.mp h]

theorem third {x y z : Op V} (hx : Letter x) (hy : Letter y) (hz : Letter z)
    (xy : active x y) (yz : active y z) (xz : ¬ active x z) :
    active (carry x y) z := by
  rw [(braid hx hy xy).2]
  have h : active (carry (carry y x) x) z := by rwa [undo _ _ (letter_inv hx)]
  exact (old_link (letter_inv hz) h).resolve_right xz

/-- The state stores one actual wire operation per slot. -/
structure Board (V I : Type) [DecidableEq V] where
  op : I → Op V
  good : ∀ i, Letter (op i)

namespace Board
variable [DecidableEq I]

def update (s : Board V I) (i j : I) : Board V I where
  op := pivot s.op i j
  good := by
    intro k
    unfold pivot
    split
    · exact stays_letter (s.good i) (s.good j)
    · exact s.good k

omit [DecidableEq I] in
theorem distinct (s : Board V I) {i j} (h : active (s.op i) (s.op j)) : i ≠ j := by
  rintro rfl
  exact (idle_iff (letter_inv (s.good i))).mpr (fun _ => rfl) h

def rule (V I : Type) [DecidableEq V] [DecidableEq I] : Rule (Board V I) I where
  links s i j := active (s.op i) (s.op j)
  move := update
  symm s i j := reverse (letter_inv (s.good i)) (letter_inv (s.good j))
  keep s i j _ u v hui hvi h := by simpa [update,pivot,hui,hvi] using h
  newEdge s i j _ u v h := by
    by_cases hui : u = i
    · subst u
      have hvi := Ne.symm ((s.update i j).distinct h)
      simp only [update,pivot,ite_true,ite_eq_right hvi] at h
      exact (old_link (letter_inv (s.good v)) h).imp_right (fun e => .inl ⟨rfl,e⟩)
    by_cases hvi : v = i
    · subst v
      have e := reverse (letter_inv ((s.update i j).good u))
        (letter_inv ((s.update i j).good i)) h
      simp only [update,pivot,ite_true,ite_eq_right hui] at e
      rcases old_link (letter_inv (s.good u)) e with old|added
      · exact .inl (reverse (letter_inv (s.good i)) (letter_inv (s.good u)) old)
      · exact .inr (.inr ⟨rfl,reverse (letter_inv (s.good j)) (letter_inv (s.good u)) added⟩)
    exact .inl (by simpa [update,pivot,hui,hvi] using h)
  enable s i j k a b hne off := by
    simpa [update,pivot,hne.symm] using third (s.good i) (s.good j) (s.good k) a b off

/-- The budgets for actual productive wire contacts and ordinary walks in
the initial graph agree for every pair of distinct slots. -/
theorem budget (s : Board V I) {i j : I} (hne : i ≠ j) (n : Nat) :
    (rule V I).Can i j s n ↔ Within (fun u v => active (s.op u) (s.op v)) i j n :=
  (rule V I).budget_iff hne

end Board
end TernaryDistance
