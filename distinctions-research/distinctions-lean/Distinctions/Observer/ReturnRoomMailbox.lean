module

public import Distinctions.Observer.ReturnRoomConvention

@[expose] public section

/-!
# Two returned words and the next departure

The same shear both preserves the mask and lets the new reading
depend on the old one without revealing it. The shear is an involution.
A single application therefore suffices for forward and reverse use.
-/

namespace Distinctions.Observer.ReturnRoom.Mask
local infixl:65 " ⊕₄ " => xor

abbrev Pair := Word × Word

/-- The two exposed counts of the opening visit. -/
def counts (w : Word) : ℕ × ℕ :=
  (w.1.toNat + w.2.toNat, w.1.toNat + (!w.2).toNat)

theorem identifies : Function.Injective counts := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- In the two-visit interface the closing visit exposes the
complementary counts. Both loads must be exchanged. -/
theorem exact_closure (x y : Word) :
    ((counts x).1 + (2 - (counts y).1) = 2 ∧
     (counts x).2 + (2 - (counts y).2) = 2) ↔ x = y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def read (u : Pair) := u.1 ⊕₄ u.2

def shear (s : Bool) (u : Pair) : Pair := (u.1 ⊕₄ rot (!s) u.2, u.2)

theorem twice (s : Bool) : Function.Involutive (shear s) := by
  intro u
  simp [shear]

theorem reading (s : Bool) (u : Pair) : read (shear s u) = update s zero u.1 u.2 := by
  simp only [read, shear, update, add_zero, assoc, comm (rot (!s) u.2), other,
    Bool.not_not]

/-- The full record permutation sends the incoming departure to the
turned port. The new departure carries the changed turned pair. -/
def contact (s : Bool) : Equiv.Perm (Pair × Pair) where
  toFun u := (u.2, shear s u.1)
  invFun v := (shear s v.2, v.1)
  left_inv u := by simp [twice s _]
  right_inv v := by simp [twice s _]

theorem issued (s : Bool) (u v : Pair) :
    read (contact s (u,v)).2 = update s zero u.1 u.2 := reading s u

/-- Recover the hidden mask from the XOR of consecutive readings. -/
theorem difference (s : Bool) (u : Pair) :
    read u ⊕₄ read (shear s u) = rot (!s) u.2 := by
  rw [reading]
  simp only [read, update, add_zero, comm u.1 u.2, assoc, cancel, other]

def decode (s : Bool) (k : Pair) : Pair :=
  let y := rot s (k.1 ⊕₄ k.2)
  (k.1 ⊕₄ y, y)

/-- The two consecutive readings are uniform and independent whenever
the two record words are. This equivalence is valid for either rotation. -/
def consecutive (s : Bool) : Equiv.Perm Pair where
  toFun u := (read u, read (shear s u))
  invFun := decode s
  left_inv u := by
    have h : rot s (rot (!s) u.2) = u.2 := by simpa using inverse (!s) u.2
    simp only [decode, difference, h]
    simp [read]
  right_inv k := by
    have first : read (decode s k) = k.1 := by simp [read, decode]
    have second := difference s (decode s k)
    rw [first, show (decode s k).2 = rot s (k.1 ⊕₄ k.2) from rfl, inverse] at second
    exact Prod.ext first ((iso k.1).1 second)

/-- The record in a mailbox can keep moving. The next opening after
each diagonal reunion lies on another diagonal. -/
def opening (i j n : ℕ) := (i+n, j+2*n)

theorem next_opening (i j n : ℕ) :
    opening i j (n+1) = ((opening i j n).1 + 1, (opening i j n).2 + 2) := by
  simp [opening, Nat.mul_add, Nat.add_assoc]

theorem distinct_diagonal (i j : ℕ) :
    Function.Injective (fun n => ((opening i j n).2 : ℤ) - (opening i j n).1) := by
  intro n m h
  simp only [opening] at h
  omega

end Distinctions.Observer.ReturnRoom.Mask

