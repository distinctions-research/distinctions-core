module

public import Spacetime.Ports
public import Spacetime.Trace
public import Spacetime.FinitePort

@[expose] public section

open Distinctions.Observer.ReturnHome
namespace Closure
open Anonymous
theorem native_D10 (w : Word) :
    usingKey (true,false) w = ReturnHome.FinitePort.D10 w := by
  rcases w with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem trace_on_ring {C : Type} [DecidableEq C] (s : Nat → Pair C) (N t : Nat) (e : t < 2*N) :
    (ReturnHome.Trace.ring act N (ReturnHome.Trace.recover act s)).v 0 t = s t :=
  ReturnHome.Trace.ring_surjective act act_twice s N t e

abbrev R := Pair (Fin 4)
abbrev Row := R × R × R
abbrev World := Row × Row
def step : World → World
  | ((p,q,r),(u,v,w)) => ((act p u,act q v,act r w),(q,r,p))
def start : World := (((0,1),(0,1),(1,2)),((3,0),(0,1),(1,2)))
def scene : Nat → World
  | 0 => start
  | n+1 => step (scene n)
def first (n : Nat) := ((scene n).1.1,(scene n).2.1)
def mid (n : Nat) := ((scene n).1.2.1,(scene n).2.2.1)
def last (n : Nat) := ((scene n).1.2.2,(scene n).2.2.2)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem certificate :
    first 1 = ((3,0),(0,1)) ∧
    first 2 = ((3,1),(1,1)) ∧
    first 3 = ((3,1),(1,2)) ∧
    (first 4).1 = (3,2) ∧
    last 4 = ((0,1),(3,1)) ∧
    last 5 = ((3,1),(3,2)) ∧
    last 6 = ((1,2),(1,2)) ∧
    mid 7 = ((1,1),(1,2)) ∧
    mid 8 = ((1,2),(2,2)) ∧
    (mid 9).1 = (1,2) ∧ (first 9).2 = (1,2) ∧
    scene 12 = start := by repeat' first | apply And.intro | rfl

theorem exact_period : ∀ t : Fin 11, scene (t.val+1) ≠ start := by decide +kernel

theorem periodic (t : Nat) : scene (12+t) = scene t := by
  induction t with
  | zero => rfl
  | succ n ih => exact congrArg step ih

#print axioms trace_on_ring
#print axioms certificate
#print axioms exact_period
#print axioms periodic
#print axioms split
#print axioms linear_ring
#print axioms Anonymous.symmetric_barrier
#print axioms Anonymous.rigidity
#print axioms Anonymous.write
end Closure

namespace Closure
open Distinctions.Observer.ReturnHome
open ReturnHome.FinitePort

/-- Terminal width of a physical ReturnHome ring requested to emulate
independent idle/active slots. Toggling a mask applies the very same XOR
pattern at launch, independent of the input and the original mask.
The read wires are XOR-linear, and decode can be arbitrary. -/
theorem actual_ring_width {h m : Nat}
    (init : Word → Bits h → Nat → State) (toggle : Bits h → Nat → State)
    (independent : ∀ x u v i, init x (ReturnHome.FinitePort.add u v) i =
        merge (init x u i) (toggle v i))
    (time : Nat) (readout : (Nat → State) → Bits m)
    (wires : ∀ s t, readout (fun i => merge (s i) (t i)) =
      ReturnHome.FinitePort.add (readout s) (readout t))
    (decoder : Bits m → Word)
    (ok : ∀ x u, decoder (readout (fun i => propagate (init x u) i time)) =
      ReturnHome.FinitePort.run (usingKey (true,false)) u x) : h+2 ≤ m := by
  have shift : Shiftable (fun x u => readout (fun i => propagate (init x u) i time)) := by
    have one (x : Word) (u v : Bits h) :
        readout (fun i => propagate (init x (ReturnHome.FinitePort.add u v)) i time) =
        ReturnHome.FinitePort.add (readout (fun i => propagate (init x u) i time))
          (readout (fun i => propagate (toggle v) i time)) := by
      rw [← wires]
      apply congrArg readout
      funext i
      rw [show init x (ReturnHome.FinitePort.add u v) =
        (fun j => merge (init x u j) (toggle v j)) from funext (independent x u v)]
      exact linear_ring _ _ _ _
    intro x y u v w eq
    dsimp only at eq ⊢
    rw [one,one,eq]
  have key := funext native_D10
  rw [key] at ok
  exact D10_width _ decoder shift ok

#print axioms actual_ring_width
end Closure
