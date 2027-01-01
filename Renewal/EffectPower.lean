module

public import Std

@[expose] public section

/-!
# Integer powers of an observable reversible action

The customer can be any type. We reason about actual functions on
all its states, with neither a numerical output nor a preferred input.
-/
namespace EffectPower
variable {S : Type} {p q : S → S}

def chain (p q : S → S) := fun s => q (p s)
infixr:65 " ⋄ " => chain

theorem assoc (a b c : S → S) : (a ⋄ b) ⋄ c = a ⋄ (b ⋄ c) := rfl
theorem left (a : S → S) : id ⋄ a = a := rfl
theorem right (a : S → S) : a ⋄ id = a := rfl

structure Inverse (p q : S → S) : Prop where
  forward : p ⋄ q = id
  backward : q ⋄ p = id

theorem Inverse.swap (v : Inverse p q) : Inverse q p :=
  ⟨v.backward,v.forward⟩

theorem Inverse.before (v : Inverse p q) {a b : S → S} (h : p ⋄ a = p ⋄ b) :
    a = b := by
  have e := congrArg (fun t => q ⋄ t) h
  change q ⋄ (p ⋄ a) = q ⋄ (p ⋄ b) at e
  rwa [← assoc,← assoc,v.backward,left,left] at e

theorem Inverse.after (v : Inverse p q) {a b : S → S} (h : a ⋄ p = b ⋄ p) :
    a = b := by
  have e := congrArg (fun t => t ⋄ q) h
  change (a ⋄ p) ⋄ q = (b ⋄ p) ⋄ q at e
  rwa [assoc,assoc,v.forward,right,right] at e

theorem Inverse.unique (v : Inverse p q) {r : S → S} (h : p ⋄ r = id) : r=q :=
  v.before (h.trans v.forward.symm)

theorem Inverse.product {a b : S → S} (v : Inverse p q) (w : Inverse a b) :
    Inverse (p ⋄ a) (b ⋄ q) := by
  constructor
  · rw [assoc,← assoc a b,w.forward,left,v.forward]
  · rw [assoc,← assoc q p,v.backward,left,w.backward]

def iter (p : S → S) : Nat → (S → S)
  | 0 => id
  | n+1 => p ⋄ iter p n

def power (p q : S → S) : Int → (S → S)
  | .ofNat n => iter p n
  | .negSucc n => iter q (n+1)

theorem zero (p q : S → S) : power p q 0 = id := rfl
theorem one (p q : S → S) : power p q 1 = p := rfl
theorem rev (p q : S → S) : power p q (-1) = q := rfl

theorem Inverse.next (v : Inverse p q) (i : Int) :
    power p q (i+1) = p ⋄ power p q i := by
  cases i with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => exact v.forward.symm
    | succ n =>
      change iter q (n+1) = p ⋄ (q ⋄ iter q (n+1))
      rw [← assoc,v.forward,left]

theorem Inverse.prev (v : Inverse p q) (i : Int) :
    power p q (i-1) = q ⋄ power p q i := by
  have e := v.next (i-1)
  rw [Int.sub_add_cancel] at e
  rw [e,← assoc,v.backward,left]

theorem Inverse.add (v : Inverse p q) (i j : Int) :
    power p q (i+j) = power p q i ⋄ power p q j := by
  cases i with
  | ofNat n =>
    change power p q ((n:Int)+j) = power p q (n:Int) ⋄ power p q j
    induction n with
    | zero => rw [Int.natCast_zero,Int.zero_add,zero,left]
    | succ n ih =>
      rw [Int.natCast_succ,show (n:Int)+1+j=n+j+1 by omega,
        v.next,v.next (n:Int),ih,assoc]
  | negSucc n =>
    rw [show Int.negSucc n = -(n:Int)-1 by omega]
    induction n with
    | zero =>
      rw [show -((0:Nat):Int)-1+j=j-1 by omega,v.prev]
      rfl
    | succ n ih =>
      rw [Int.natCast_succ,show -((n:Int)+1)-1=(-(n:Int)-1)-1 by omega,
        show -(n:Int)-1-1+j= -(n:Int)-1+j-1 by omega,v.prev,v.prev (-(n:Int)-1),ih,assoc]

theorem Inverse.opposite (v : Inverse p q) (i : Int) :
    Inverse (power p q i) (power p q (-i)) := by
  constructor
  · rw [← v.add,show i+ -i=0 by omega,zero]
  · rw [← v.add,show -i+i=0 by omega,zero]

end EffectPower
