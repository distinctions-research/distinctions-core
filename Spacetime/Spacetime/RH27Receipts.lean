module

public import Std

@[expose] public section

/- Binary local identities for The price of a temporary witness.
   Zero means the first outlet. No dynamical or continuum claim. -/
namespace ReturnHome27.Receipts
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000
local infixl:55 " ⊻ " => Bool.xor

def check (j k tag : Bool) : Bool := !(j ⊻ k ⊻ tag)

theorem forcedParity (h : Bool → Bool → Bool → Bool)
    (a : ∀ x y z, h (!x) y z = !(h x y z))
    (b : ∀ x y z, h x (!y) z = !(h x y z))
    (c : ∀ x y z, h x y (!z) = !(h x y z)) (x y z : Bool) :
    h x y z = (h false false false ⊻ x ⊻ y ⊻ z) := by
  have p : ∀ y z, h true y z = !(h false y z) := a false
  have q : ∀ z, h false true z = !(h false false z) := b false false
  have r : h false false true = !(h false false false) := c false false false
  cases x <;> cases y <;> cases z <;> (try rw [p]) <;>
    (try rw [q]) <;> (try rw [r]) <;> cases h false false false <;> rfl

theorem substitution :
    ∀ j k z : Bool, check (!j) k z = !(check j k z) := by decide

abbrev Words := Bool × Bool × Bool × Bool × Bool × Bool

def phi (a n : Bool) : Bool × Bool := (a, n ⊻ a)

theorem phiTwice :
    ∀ a n : Bool, phi (phi a n).1 (phi a n).2 = (a,n) := by decide

def send (x y k m t n : Bool) : Words :=
  let s := t ⊻ k ⊻ m
  let j := if s then y else x
  let h := if s then x else y
  let u := (phi s n).1
  let v := (phi s n).2
  (j,k,j ⊻ k ⊻ u,h,m,h ⊻ m ⊻ v)

def recover (p : Words) : Words :=
  let (j,k,z,h,m,w) := p
  let (s,n) := phi (j ⊻ k ⊻ z) (h ⊻ m ⊻ w)
  (if s then h else j, if s then j else h, k,m,s ⊻ k ⊻ m,n)

theorem exactRecovery :
    ∀ x y k m t n : Bool, recover (send x y k m t n) = (x,y,k,m,t,n) := by decide

def live (p : Words) : Bool × Bool :=
  let (j,k,z,h,m,w) := p
  (check j k z,check h m w)

theorem oneRecognizes :
    ∀ x y k m t n : Bool,
    let b := live (send x y k m t n)
    (b.1 ⊻ b.2) = n := by decide

theorem portAndJob :
    ∀ x y k m t : Bool,
    let (j,u,z,h,v,w) := send x y k m t true
    check h v w = (t ⊻ k ⊻ m) ∧
    (if check j u z then j else h) = x := by decide

def hit (active j f c v : Bool) : Bool × Bool × Bool :=
  if active then (v ⊻ j,c ⊻ j,f) else (f,c,v)

def undo (active j : Bool) (p : Bool × Bool × Bool) : Bool × Bool × Bool :=
  let (f,c,v) := p
  if active then (v,c ⊻ j,f ⊻ j) else p

theorem inverseHit :
    ∀ a j f c v : Bool, undo a j (hit a j f c v) = (f,c,v) := by decide

theorem jobWrite :
    ∀ a j f c v : Bool,
    ((hit a j f c v).2.1 ⊻ (hit a (!j) f c v).2.1) = a := by decide

def nextSide (s t x f g v w : Bool) : Bool :=
  t ⊻ (hit (!s) x f false v).1 ⊻ (hit s x g false w).1

theorem oldJobControls :
    ∀ s t x f g v w : Bool, nextSide s t (!x) f g v w = !(nextSide s t x f g v w) :=
  by decide

theorem oldSideControls :
    ∀ s t x f g v w : Bool,
    (nextSide s t x f g v w ⊻ nextSide (!s) t x f g v w) = (f ⊻ g ⊻ v ⊻ w) :=
  by decide

#print axioms forcedParity
#print axioms substitution
#print axioms phiTwice
#print axioms exactRecovery
#print axioms oneRecognizes
#print axioms portAndJob
#print axioms inverseHit
#print axioms jobWrite
#print axioms oldJobControls
#print axioms oldSideControls
end ReturnHome27.Receipts
