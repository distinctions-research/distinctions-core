module

public import Transfer
public import Parity

@[expose] public section

/-!
# Equality in the bounds

Two states with two different labeled contacts. Each uses the same
pair of states, so one cannot read the label from the endpoints.
The first channel points from false to true, the second from true to
false. Its detector therefore has a minus sign on the listed edge.
-/
namespace Seed.Examples
open Network

def pairLaw (h : Nat) : Network Bool where
  sites := [false,true]
  bonds := [⟨false,true,0⟩,⟨false,true,1⟩]
  rest := []
  H := h
  D := (h : Int) + 2
  positive := by omega
  holding := by omega
  balance := by
    intro f
    simp only [S,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    rw [Int.add_mul,twice]; omega

def seed (r : Int) : Flow Bool := fun e => if e.label = 0 then r else 0
def other (r : Int) : Flow Bool := fun e => if e.label = 1 then -r else 0
def pulse : Trace Bool
  | 0, x => if x then 1 else -1
  | _+1, _ => 0

theorem seed_start (h : Nat) :
    (pairLaw h).Carries (seed ((h:Int)+2)) (pulse 0) := by
  intro f
  simp [pairLaw,pair,S,grad,pulse,seed,Int.mul_sub,Int.mul_add,Int.mul_neg]
  omega

theorem flat_run (n : Nat) : (pairLaw 2).Runs pulse n := by
  intro t _ f
  cases t <;> simp [pairLaw,pair,pulse,S,Int.mul_add,Int.mul_neg] <;> omega

theorem sharp_even :
    let G := pairLaw 2
    G.Carries (seed 4) (pulse 0) ∧ G.Runs pulse 2 ∧
    pair G.bonds (other 4) (seed 4) = 0 ∧ Q G.bonds (other 4) = 16 ∧
    Q G.bonds (seed 4) = 16 ∧ G.measured (seed 4) pulse 2 = -8 ∧
    G.measured (other 4) pulse 2 = 8 := by
  exact ⟨seed_start 2,flat_run 2,rfl,rfl,rfl,rfl,rfl⟩

theorem sharp_odd :
    let G := pairLaw 0
    G.Carries (seed 2) (Timing.signal 0) ∧ G.Runs Timing.signal 1 ∧
    pair G.bonds (other 2) (seed 2) = 0 ∧ Q G.bonds (other 2) = 4 ∧
    Q G.bonds (seed 2) = 4 ∧ G.measured (seed 2) Timing.signal 1 = -4 ∧
    G.measured (other 2) Timing.signal 1 = 4 := by
  refine ⟨seed_start 0,?_,rfl,rfl,rfl,rfl,rfl⟩
  intro t _ f
  simp [pairLaw,pair,S,Timing.signal,Timing.phase,Int.mul_neg,Int.mul_add,twice]
  omega

theorem sharp_single :
    let G := Timing.swap
    G.Carries Timing.initial (Timing.signal 0) ∧ G.Runs Timing.signal 1 ∧
    Q G.bonds Timing.initial = 1 ∧ G.measured Timing.initial Timing.signal 1 = -2 := by
  exact ⟨Timing.starts,Timing.runs_for 1,rfl,rfl⟩

end Seed.Examples
