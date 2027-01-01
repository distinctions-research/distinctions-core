module

public import Distinctions.Observer.EncounterLoanMarks
public import Mathlib.Logic.Function.Basic

@[expose] public section

/-!
# Every opposing word occurs on a fresh front

A cut retains one bit per ray on both streams, including rays
whose next interaction lies beyond the rectangle. Advancing one
crossing is a permutation of that complete cut. The prefix can be
an arbitrary finite schedule, including all earlier rows. For a
single row the opposing rays are distinct. The same proof applies
to a column by exchanging the streams.
-/

namespace Distinctions.Observer.EncounterLoan

abbrev Cut (I J : Type*) := (I → Bool) × (J → Bool)

namespace Cut

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

def view (c : Cut I J) (i : I) (j : J) : Marks := (c.1 i,c.2 j)

def set (c : Cut I J) (i : I) (j : J) (p : Marks) : Cut I J :=
  (Function.update c.1 i p.1,Function.update c.2 j p.2)

theorem view_set (c : Cut I J) (i : I) (j : J) (p : Marks) :
    view (set c i j p) i j = p := by simp [set,view]

theorem overwrite (c : Cut I J) (i : I) (j : J) (p q : Marks) :
    set (set c i j p) i j q = set c i j q := by
  simp [set]

theorem put_back (c : Cut I J) (i : I) (j : J) :
    set c i j (view c i j) = c := by simp [set,view]

def cross (p : Marks ≃ Marks) (i : I) (j : J) : Cut I J ≃ Cut I J where
  toFun c := set c i j (p (view c i j))
  invFun c := set c i j (p.symm (view c i j))
  left_inv c := by simp only [view_set,Equiv.symm_apply_apply,overwrite,put_back]
  right_inv c := by simp only [view_set,Equiv.apply_symm_apply,overwrite,put_back]

def advance (p : Marks ≃ Marks) : List (I × J) → Cut I J ≃ Cut I J
  | [] => Equiv.refl _
  | (i,j) :: ps => (cross p i j).trans (advance p ps)

variable (g : Rule)

theorem mirror (c : Cut I J) (i : I) (j : J) :
    (cross g.step i j c).swap = cross g.step j i c.swap := by
  change (set c i j (g.step (c.1 i,c.2 j))).swap =
    set c.swap j i (g.step (c.2 j,c.1 i))
  rw [g.equivariant]
  rfl

/-- Read the incident marks from the evolving cut before each crossing. -/
def incoming (i : I) : Cut I J → List J → List Bool
  | _, [] => []
  | c, j :: js => c.2 j :: incoming i (cross g.step i j c) js

def trades (i : I) : Cut I J → List J → ℕ
  | _, [] => 0
  | c, j :: js => (g.trade (c.1 i) (c.2 j)).toNat + trades i (cross g.step i j c) js

theorem actually (i : I) (c : Cut I J) (js : List J) :
    trades g i c js = hits g (c.1 i) (incoming g i c js) := by
  induction js generalizing c with
  | nil => rfl
  | cons j js ih =>
    rw [trades,incoming,hits,ih]
    have he : (cross g.step i j c).1 i = (g.step (c.1 i,c.2 j)).1 :=
      congrArg Prod.fst (view_set c i j _)
    rw [he]

theorem reads (i : I) (c : Cut I J) (js : List J) (h : js.Nodup) :
    incoming g i c js = js.map c.2 := by
  induction js generalizing c with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨hj,hs⟩ := List.nodup_cons.mp h
    rw [incoming,ih _ hs,List.map_cons]
    congr 1
    apply List.map_congr_left
    intro k hk
    have ne : k ≠ j := fun he => hj (he ▸ hk)
    exact Function.update_of_ne ne _ _

omit [DecidableEq I] in
theorem can_assign (js : List J) (h : js.Nodup) (w : List Bool) (hw : w.length = js.length) :
    ∃ f : J → Bool, js.map f = w := by
  induction js generalizing w with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hw
    exact ⟨fun _ => false,rfl⟩
  | cons j js ih =>
    obtain ⟨hj,hs⟩ := List.nodup_cons.mp h
    cases w with
    | nil => contradiction
    | cons b w =>
      obtain ⟨f,rfl⟩ := ih hs w (by simpa using hw)
      refine ⟨Function.update f j b,?_⟩
      rw [List.map_cons,Function.update_self]
      congr 1
      apply List.map_congr_left
      intro k hk
      exact Function.update_of_ne (fun he : k = j => hj (he ▸ hk)) _ _

theorem fresh (prefixSteps : List (I × J)) (i : I) (js : List J) (h : js.Nodup)
    (x : Bool) (w : List Bool) (hw : w.length = js.length) :
    ∃ start : Cut I J, let c := advance g.step prefixSteps start; c.1 i = x ∧ incoming g i c js = w ∧ trades g i c js = hits g x w := by
  obtain ⟨f,hf⟩ := can_assign js h w hw
  obtain ⟨start,hs⟩ := (advance g.step prefixSteps).surjective (fun _ => x,f)
  refine ⟨start,?_⟩
  dsimp only
  rw [hs,actually,reads _ _ _ _ h]
  exact ⟨rfl,hf,congrArg (hits g x) hf⟩

theorem deadline_iff (prefixSteps : List (I × J)) (i : I) (js : List J) (h : js.Nodup) :
    (∀ start, 0 < trades g i (advance g.step prefixSteps start) js) ↔ Bound g js.length := by
  constructor
  · intro all x w hw
    obtain ⟨start,_,_,ht⟩ := fresh g prefixSteps i js h x w hw
    exact ht ▸ all start
  · intro hb start
    rw [actually,reads _ _ _ _ h]
    exact hb _ _ (List.length_map _)

end Cut
end Distinctions.Observer.EncounterLoan
