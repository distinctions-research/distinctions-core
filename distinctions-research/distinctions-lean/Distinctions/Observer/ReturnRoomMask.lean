module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# The two-bit mask alphabet

Every permutation fixing zero and moving all three nonzero letters
is one of two inverse rotations. No linearity assumption is needed.
-/

namespace Distinctions.Observer.ReturnRoom.Mask

abbrev Word := Bool × Bool
def zero : Word := (false, false)
def xor (x y : Word) : Word := (x.1 ^^ y.1, x.2 ^^ y.2)
local infixl:65 " ⊕₄ " => xor

def rot (s : Bool) (x : Word) : Word :=
  if s then (x.1 ^^ x.2, x.1) else (x.2, x.1 ^^ x.2)

@[simp] theorem zero_add (x : Word) : zero ⊕₄ x = x := by simp [xor, zero]
@[simp] theorem add_zero (x : Word) : x ⊕₄ zero = x := by simp [xor, zero]
@[simp] theorem self (x : Word) : x ⊕₄ x = zero := by simp [xor, zero]
@[simp] theorem rot_zero (s : Bool) : rot s zero = zero := by cases s <;> rfl

theorem comm (x y : Word) : x ⊕₄ y = y ⊕₄ x := by simp [xor, Bool.xor_comm]
theorem assoc (x y z : Word) : x ⊕₄ y ⊕₄ z = x ⊕₄ (y ⊕₄ z) := by
  simp [xor, Bool.xor_assoc]
@[simp] theorem cancel (x y : Word) : x ⊕₄ (x ⊕₄ y) = y := by rw [← assoc, self, zero_add]
@[simp] theorem cancel_right (x y : Word) : x ⊕₄ y ⊕₄ y = x := by rw [assoc, self, add_zero]

theorem iso (x : Word) : Function.Bijective (xor x) :=
  Function.Involutive.bijective (cancel x)

theorem inverse (s : Bool) (x : Word) : rot (!s) (rot s x) = x := by
  obtain ⟨a,b⟩ := x
  cases s <;> cases a <;> cases b <;> rfl

theorem other (s : Bool) (x : Word) : x ⊕₄ rot s x = rot (!s) x := by
  obtain ⟨a,b⟩ := x
  cases s <;> cases a <;> cases b <;> rfl

theorem inverse_iso (s : Bool) : Function.Bijective (rot s) :=
  ⟨Function.LeftInverse.injective (inverse s),
   fun x => ⟨rot (!s) x, by simpa using inverse (!s) x⟩⟩

theorem rot_add (s : Bool) (x y : Word) : rot s (x ⊕₄ y) = rot s x ⊕₄ rot s y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases s <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem direction (s t : Bool) (h : ∀ x, rot s x = rot t x) : s = t := by
  have a := h (true, false)
  cases s <;> cases t <;> first | rfl | contradiction

/-- Translates of opposite rotations always meet, at the difference
of the two offsets. -/
theorem crossing (s t : Bool) (ne : s ≠ t) (x y : Word) :
    rot s (x ⊕₄ y) ⊕₄ x = rot t (x ⊕₄ y) ⊕₄ y := by
  have et : t = !s := by cases s <;> cases t <;> first | rfl | contradiction
  rw [et, ← other, comm (x ⊕₄ y), assoc, cancel_right]

theorem rotation (f : Word → Word) (hz : f zero = zero) (inj : Function.Injective f)
    (moves : ∀ x, x ≠ zero → f x ≠ x) : ∃ s, ∀ x, f x = rot s x := by
  let a : Word := (false,true)
  let b : Word := (true,false)
  let c : Word := (true,true)
  have possibilities : ∀ i j k : Word,
      i ≠ zero → i ≠ a → j ≠ zero → j ≠ b → k ≠ zero → k ≠ c →
      i ≠ j → i ≠ k → j ≠ k →
      ∃ s, i = rot s a ∧ j = rot s b ∧ k = rot s c := by
    unfold a b c
    rintro ⟨i,j⟩ ⟨k,l⟩ ⟨m,n⟩
    cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;> decide
  have nz : ∀ x, x ≠ zero → f x ≠ zero := fun x h e => h (inj (e.trans hz.symm))
  obtain ⟨s, ha, hb, hc⟩ := possibilities (f a) (f b) (f c)
    (nz a (by decide)) (moves a (by decide)) (nz b (by decide)) (moves b (by decide))
    (nz c (by decide)) (moves c (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  refine ⟨s, ?_⟩
  rintro ⟨i,j⟩
  cases i <;> cases j
  · exact hz.trans (rot_zero s).symm
  · exact ha
  · exact hb
  · exact hc

end Distinctions.Observer.ReturnRoom.Mask

