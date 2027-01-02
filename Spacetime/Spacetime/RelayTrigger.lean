module
/- Local trigger. Generic finite Latin shifts with a derangement of selectors.
   No finiteness is needed to exhibit exactly two bad selectors per lit pair. -/
public import Init
@[expose] public section
namespace RelayTrigger

structure Table (A H : Type) where
  shift : H → A → A
  undo : H → A → A
  sel : A → A → H
  succ : H → H
  pred : H → H
  ul : ∀ h a, undo h (shift h a) = a
  ur : ∀ h b, shift h (undo h b) = b
  pick : ∀ h a b, shift h a = b ↔ h = sel a b
  sl : ∀ h, pred (succ h) = h
  sr : ∀ h, succ (pred h) = h
  ne : ∀ h, succ h ≠ h

namespace Table
variable {A H : Type} [DecidableEq A] (t : Table A H)

def step (h : H) : Option A × Option A → Option A × Option A
| (none,none) => (none,none)
| (some a,none) => (some a, some (t.shift h a))
| (none,some b) => (some (t.undo (t.succ h) b), some b)
| (some a,some b) =>
  if t.shift h a = b then (some a,none)
  else if t.shift (t.succ h) a = b then (none,some b)
  else (some a,some b)

omit [DecidableEq A] in
theorem apart (h : H) (a b : A) (e : t.shift (t.succ h) a = b) :
    t.shift h a ≠ b := by
  intro h0
  exact t.ne h (((t.pick _ a b).mp e).trans ((t.pick _ a b).mp h0).symm)

theorem reverse (h : H) (x : Option A × Option A) : t.step h (t.step h x) = x := by
  rcases x with ⟨_|a, _|b⟩
  · rfl
  · have e := t.ur (t.succ h) b
    simp [step,t.apart h _ _ e,e]
  · simp [step]
  · by_cases e : t.shift h a = b
    · simp [step,e]
    · by_cases f : t.shift (t.succ h) a = b
      · have g : t.undo (t.succ h) b = a := by rw [← f,t.ul]
        simp [step,e,f,g]
      · simp [step,e,f]

def lit (x : Option A × Option A) : Prop := x.1 ≠ none ∧ x.2 ≠ none

theorem transmit (h : H) (a : A) :
    lit (t.step h (some a,none)) ∧ lit (t.step h (none,some a)) := by
  simp [step,lit]

theorem exactlyTwo (a b : A) :
    ∃ i j : H, i ≠ j ∧ ∀ h : H,
      ¬lit (t.step h (some a,some b)) ↔ h = i ∨ h = j := by
  refine ⟨t.sel a b,t.pred (t.sel a b),?_,?_⟩
  · intro e
    exact t.ne (t.sel a b) ((congrArg t.succ e).trans (t.sr _))
  · intro h
    have f : t.succ h = t.sel a b ↔ h = t.pred (t.sel a b) := by
      constructor
      · intro e
        rw [← e,t.sl]
      · intro e
        rw [e,t.sr]
    rw [← f, ← t.pick (t.succ h) a b, ← t.pick h a b]
    simp only [step]
    split
    · simp_all [lit]
    · split <;> simp_all [lit]
end Table

end RelayTrigger
