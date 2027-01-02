module

public import Std

@[expose] public section

namespace ReturnHome35
open Lean.Grind
set_option maxHeartbeats 500000
def arrive (p : Bool × Bool) := (p.2, xor p.1 p.2)
def leave (p : Bool × Bool) := (xor p.1 p.2, p.1)
def cross (a b : Bool) :=
  let j := arrive (a,b)
  let k := leave (a,j.2)
  (j.1,k.1,k.2)

theorem inv : ∀ p, leave (arrive p) = p := by
  rintro ⟨a,b⟩
  cases a <;> cases b <;> rfl
theorem cube : ∀ p, arrive (arrive (arrive p)) = p := by
  rintro ⟨a,b⟩
  cases a <;> cases b <;> rfl
theorem relay : ∀ a b, cross a b = (b,b,a) := by decide
theorem sameFails : ¬ (∀ a b : Bool, arrive (a,(arrive (a,b)).2) = (b,a)) := by decide

variable {T : Type}
theorem reciprocity (v : Bool → Bool → T)
    (comm : ∀ a b, v a b = v b a)
    (h : v false true ≠ v true true)
    (pair : v true true = v false false ∨ v true true = v false true) :
    ∀ a b, v a b = v false (xor a b) := by
  intro a b
  cases a <;> cases b
  · rfl
  · rfl
  · exact comm true false
  · exact pair.resolve_right (Ne.symm h)

theorem commonRate (j : Bool → Int) (a : Bool) :
    j a + j (!a) = j false + j true := by
  cases a
  · rfl
  · exact Int.add_comm _ _

-- A passing stream releases the previously held value on each accepted encounter.
def pass : T → List T → List T
| a, [] => [a]
| a, b::xs => a::pass b xs
theorem allJobs (a : T) (xs : List T) : pass a xs = a::xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => simp [pass,ih]

-- A skipped encounter requires the current worker to equal the held bit
-- in order for the two permutations to agree on an input word.
def count : List Bool → Bool → Nat
| [], _ => 1
| take::rest, a =>
   if take then count rest false + count rest true
   else count rest a
theorem agreements (xs : List Bool) (a : Bool) :
    count xs a = 2 ^ (xs.count true) := by
  induction xs generalizing a with
  | nil => simp [count]
  | cons b xs ih =>
    cases b <;> simp [count,ih,Nat.pow_succ,Nat.mul_two]

-- Squared amplitudes, no real/complex library needed.
theorem phases (x y u v : Int) :
    ((x-u)^2+(y-v)^2) - ((x+u)^2+(y+v)^2) = -4*(x*u+y*v) := by grind
theorem reflection (a b ux vx : Int) (h : 2*a*ux + b*vx = 0) :
    b*vx = -2*a*ux := by grind
theorem renewal (s f k : Int) (h : (k-f)*(3*k+s)=3*k*(k-s)) :
    f*(3*k+s)=4*k*s := by grind
end ReturnHome35

namespace ReturnHome35
def signBit (L R l r : Bool) := xor (L && l) (R && r)
theorem birthSigns : ∀ L R a, signBit L R a a = ((xor L R) && a) := by decide
theorem leftSigns : ∀ L R l r b,
    xor (signBit L R l r) (signBit L R b r) = (L && xor l b) := by decide
theorem rightSigns : ∀ L R l r b,
    xor (signBit L R l r) (signBit L R l (xor r b)) = (R && b) := by decide
theorem matchedSigns : ∀ L a, signBit L L a a = false := by decide
end ReturnHome35
