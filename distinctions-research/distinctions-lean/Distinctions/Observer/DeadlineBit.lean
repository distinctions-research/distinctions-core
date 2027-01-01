module

public import Distinctions.Observer.DeadlineThree

@[expose] public section

/-!
# A binary channel after each missed deadline

Once a station fixes its own observations, one incoming bit can
select at most two continuations. We allow the selection to depend
on the entire pair of remote flags and on the receiver's observations.
This even allows a sender to know more than a distributed one could.
No communication restriction is placed on the other direction.
-/

namespace Distinctions.Observer.Deadline

/-- Two possible continuations after fixing the local observations.
These can be chosen separately at every node in the strategy tree. -/
def Binary {ds : List Bool} (f : Packet → Strategy ds) : Prop :=
  ∀ s t, ∃ X Y, ∀ p : Packet, p.start = s → p.finish = t → f p = X ∨ f p = Y

def OneBit : {ds : List Bool} → Strategy ds → Prop
  | [], _ => True
  | d :: _, .step _ f => (d = true → Binary f) ∧ ∀ p, OneBit (f p)

theorem Fresh.oneBit {ds : List Bool} {A : Strategy ds} (h : Fresh A) : OneBit A := by
  induction ds with
  | nil => cases A; trivial
  | cons d ds ih =>
    cases A with | step c f =>
    refine ⟨?_,fun p => ih (h.2 p)⟩
    intro hd s t
    subst d
    · refine ⟨f ⟨s,false,t,false⟩,f ⟨s,false,t,true⟩,?_⟩
      rintro ⟨x,y,w,z⟩ rfl rfl
      rw [h.1]
      cases z
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem Binary.cover {ds : List Bool} {f : Packet → Strategy ds} (h : Binary f)
    (p q r : Packet) (ps : p.start = r.start) (pt : p.finish = r.finish)
    (qs : q.start = r.start) (qt : q.finish = r.finish) (hne : f p ≠ f q) :
    f r = f p ∨ f r = f q := by
  obtain ⟨X,Y,g⟩ := h r.start r.finish
  rcases g p ps pt with a|a <;> rcases g q qs qt with b|b <;>
    rcases g r rfl rfl with d|d <;>
    first | exact Or.inl (d.trans a.symm) | exact Or.inr (d.trans b.symm) |
      exact False.elim (hne (a.trans b.symm))

end Distinctions.Observer.Deadline
