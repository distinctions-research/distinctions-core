module

public import Distinctions.Observer.LearnerQuantum
public import Distinctions.Observer.LearnerHistory
public import Distinctions.Observer.CollisionSchedule

@[expose] public section

/-!
# Occupied lines of a permutation collision

At a given public history a pure input word fixes a single incoming
address. The address can be different at a different public history.
-/

noncomputable section
namespace Distinctions.Observer.LearnerBlocks

open LearnerGate Scheduled

instance tapeIndex (n : ℕ) : Fintype (Tape n) := Fintype.ofFinite _

abbrev PrivateTape (n : ℕ) := EuclideanSpace ℂ (Address n)

variable {n : ℕ}

open Classical in
def basis (p : Word) (a : Address n) : CollisionCut.Material (PrivateTape n) :=
  fun q => if q = p then EuclideanSpace.single a (1:ℂ) else 0

def line (p : Word) (a : Address n) : CollisionSchedule.MaterialSpace (PrivateTape n) :=
  Submodule.span ℂ {basis p a}

theorem live (p : Word) (a : Address n) : basis p a p ≠ 0 := by
  classical
  intro h
  have := congrArg (fun v : PrivateTape n => v a) h
  simp [basis, EuclideanSpace.single_apply] at this

def Implements (W : Equiv.Perm (Wires n)) (C : CollisionCut.Collision (PrivateTape n)) : Prop :=
  ∀ (x y : Bool) (p : Word) (a : Address n),
    C.U x y (basis p a) = if y = (W (x,p,a)).1 then
      basis (W (x,p,a)).2.1 (W (x,p,a)).2.2 else 0

def Emits (W : Equiv.Perm (Wires n)) (ds : Program) (p : Word) (a : Address n)
    (y : Bool) (t : Address n) : Prop :=
  ∀ x, W (x,p,a) = (y,send ds t x)

def fault : QuantumDate.Exposure → Fault
  | .clean => .clean
  | .left => .left
  | .right => .right

theorem exhaustive (f : Fault) : ∃ e, fault e = f := by
  cases f
  · exact ⟨.clean,rfl⟩
  · exact ⟨.left,rfl⟩
  · exact ⟨.right,rfl⟩

end Distinctions.Observer.LearnerBlocks
