module

public import Distinctions.Observer.WitnessMergeCompiler

@[expose] public section

/-!
# A binary pulse can be read at two consecutive physical dates

The computation can also use the orientation of the colors. In that case
the simulated gates alternate. Their labels still obey the same public
accounting at every intermediate date.
-/

namespace Distinctions.Observer.WitnessMerge.Seven

variable {J : Type} (G : Gates J) (r : Colors J)

def masks : Nat → Bits J
  | 0 => occupied r
  | n+1 => V G (iterate reflect r (n+1)) (masks n)

def physical (k : Nat) : State J := iterate (tick G) (r,fun _ => 0) k

theorem ordinary (hs : TagInvariant G) (n : Nat) :
    masks G r n = iterate (V G r) (occupied r) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [masks,ih]
    change _ = V G r (iterate (V G r) (occupied r) n)
    rcases reflect_orbit r (n+1) with h|h
    · rw [h]
    · rw [h,hs]

theorem starts (n : Nat) :
    allowed (iterate reflect r n) (masks G r n) ∧
    physical G r (3*n) = encode (iterate reflect r n) (masks G r n) (masks G r n) := by
  induction n with
  | zero => exact ⟨(launch r).1,(launch r).2.symm⟩
  | succ n ih =>
    have step := three_returns G (iterate reflect r n) (masks G r n) ih.1
    rw [Nat.mul_succ]
    refine ⟨G.legal false _ off _ (off_allowed _) (reflect_allowed ih.1),?_⟩
    change tick G (tick G (tick G (physical G r (3*n)))) = _
    rw [ih.2]
    exact step.2.2

theorem public_signal (x : Bits J) (hx : allowed r x) (j : J) :
    showBits r x j ≠ 0 ↔ x j = true := by
  by_cases h : r j = 0
  · simp [showBits,publicBit,hx j h]
  cases hj : x j <;> simp [showBits,publicBit,hj,h]

theorem pulse (n : Nat) (j : J) :
    (physical G r (3*n+1)).1 j = 0 ∧
    ((physical G r (3*n+2)).1 j ≠ 0 ↔ masks G r (n+1) j = true) ∧
    ((physical G r (3*n+3)).1 j ≠ 0 ↔ masks G r (n+1) j = true) := by
  have a := starts G r n
  have h := three_returns G (iterate reflect r n) (masks G r n) a.1
  have b := (starts G r (n+1)).1
  have c : allowed (iterate reflect r n) (masks G r (n+1)) := by
    have e := reflect_allowed b
    rw [iterate,reflect_twice] at e
    exact e
  change (tick G (physical G r (3*n))).1 j = 0 ∧
    ((tick G (tick G (physical G r (3*n)))).1 j ≠ 0 ↔ _) ∧
    ((tick G (tick G (tick G (physical G r (3*n))))).1 j ≠ 0 ↔ _)
  rw [a.2,h.2.2,h.2.1,h.1]
  exact ⟨rfl,public_signal _ _ c j,public_signal _ _ b j⟩

end Distinctions.Observer.WitnessMerge.Seven
