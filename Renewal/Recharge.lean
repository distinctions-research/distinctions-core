module

public import Collision

@[expose] public section

/-!
# Delayed recharge within the same unordered choice of three members

All three members carry a local cell. Only the target uses its cell.
The two readers exchange their own cells with the parity of two
separate arriving pairs. Each raw bit can be perfectly fair.
Changing the arriving pairs cannot affect the current report. It
can affect what either reader does as the target on a later contact.
-/
namespace Collision.Bank

abbrev Pair := Bool × Bool
def parity (p : Pair) := p.1 ^^ p.2
def exchange (u : Bool) (p : Pair) : Bool × Pair := (parity p, (p.1,p.1 ^^ u))

theorem parity_swap (u : Bool) (p : Pair) :
    (exchange u p).1 = parity p ∧ parity (exchange u p).2 = u ∧
    exchange (exchange u p).1 (exchange u p).2 = (u,p) := by
  rcases p with ⟨x,y⟩
  decide +revert

def mass (a b : Nat) (p : Pair) := if parity p then b else a

theorem uniform_marginals (a b : Nat) (x : Bool) :
    mass a b (x,false) + mass a b (x,true) = a+b ∧
    mass a b (false,x) + mass a b (true,x) = a+b := by
  cases x <;> simp [mass,parity,Nat.add_comm]

structure Cell where
  data : Member
  localBit : Bool
  deriving DecidableEq, Repr

structure Scene where
  left : Cell
  right : Cell
  target : Cell
  rawL : Pair
  rawR : Pair
  deriving DecidableEq, Repr

def hit (p : Scene) : Scene :=
  let l := exchange p.left.localBit p.rawL
  let r := exchange p.right.localBit p.rawR
  let t := contact p.left.data.report p.right.data.report p.target.data p.target.localBit
  ⟨⟨p.left.data,l.1⟩,⟨p.right.data,r.1⟩,⟨t.1,t.2⟩,l.2,r.2⟩

theorem reversible (p : Scene) : hit (hit p) = p := by
  have l := (parity_swap p.left.localBit p.rawL).2.2
  have r := (parity_swap p.right.localBit p.rawR).2.2
  simp only [hit,l,r,inverse]

theorem preserves (p : Scene) :
    (hit p).left.data = p.left.data ∧ (hit p).right.data = p.right.data ∧
    payload (hit p).target.data = payload p.target.data := by
  exact ⟨rfl,rfl,conserved _ _ _ _⟩

theorem delay (p : Scene) (a b : Pair) :
    (hit {p with rawL := a, rawR := b}).target = (hit p).target ∧
    (hit {p with rawL := a, rawR := b}).left.localBit = parity a ∧
    (hit {p with rawL := a, rawR := b}).right.localBit = parity b := by
  exact ⟨rfl,rfl,rfl⟩

def rotate (p : Scene) (l r : Pair) := Scene.mk p.right p.target p.left l r

/-- The old target actually teaches. The old left reader now uses the
parity it received. No new raw bit is read by this target. -/
theorem succession (p : Scene) (agree : p.left.data.report = p.right.data.report)
    (ready : p.target.localBit = false) (l r : Pair) :
    let step := hit p
    let after := hit (rotate step l r)
    step.target.data.report = p.left.data.report ∧
    after.target.data.report = (p.left.data.report ^^ parity p.rawL) := by
  simp [hit,rotate,contact,write,exchange,agree,ready]

def stockLevel (p : Scene) : Int :=
  (p.left.localBit.toNat : Int) + p.right.localBit.toNat + p.target.localBit.toNat

def charged (p : Scene) : Int :=
  burn (parity p.rawL) (parity (hit p).rawL) +
  burn (parity p.rawR) (parity (hit p).rawR)

def performed (p : Scene) := flow p.left.data.report p.right.data.report
  p.target.data p.target.localBit

theorem balance (p : Scene) : performed p =
    charged p + (stockLevel (hit p)-stockLevel p) := by
  have a := (parity_swap p.left.localBit p.rawL).2.1
  have b := (parity_swap p.right.localBit p.rawR).2.1
  simp only [performed,flow,charged,burn,stockLevel,hit,a,b,
    (parity_swap _ _).1]
  omega

theorem backward (p : Scene) :
    charged (hit p) = -charged p ∧ performed (hit p) = -performed p := by
  have e : charged (hit p) = -charged p := by
    unfold charged burn
    rw [reversible]; omega
  rw [e,balance,balance, reversible,e]
  omega

end Collision.Bank
