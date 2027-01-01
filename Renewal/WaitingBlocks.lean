module

public import WaitingRank

@[expose] public section

/-!
# Cyclicity separates rank-one perturbations

Represent the projector at the receiver as the outer product of its
tag vector. The eigenvector equation is tested against every vector.
This is an exact real-symmetric calculation in common integer units.
-/
namespace Waiting
open Seed
variable {I : Type}

def power (H : (I → Int) → (I → Int)) (tag : I → Int) : Nat → (I → Int)
  | 0 => tag
  | n+1 => H (power H tag n)

structure OrderBlock (I : Type) where
  xs : List I
  H : (I → Int) → (I → Int)
  tag : I → Int
  symmetric : ∀ u v, pair xs (H u) v = pair xs (H v) u
  cyclic : ∀ u, (∃ i ∈ xs, u i ≠ 0) → ∃ k, pair xs (power H tag k) u ≠ 0

namespace OrderBlock
variable (g : OrderBlock I)
def amp (v : I → Int) := pair g.xs g.tag v

structure Mode (s E : Int) (v : I → Int) : Prop where
  live : ∃ i ∈ g.xs, v i ≠ 0
  equation : ∀ w, pair g.xs (g.H w) v + s*g.amp w*g.amp v = E*pair g.xs w v

theorem visible {s E : Int} {v : I → Int} (m : g.Mode s E v) : g.amp v ≠ 0 := by
  intro zero
  have all (k : Nat) : pair g.xs (power g.H g.tag k) v = 0 := by
    induction k with
    | zero => exact zero
    | succ k ih =>
      have e := m.equation (power g.H g.tag k)
      rw [zero,ih,Int.mul_zero,Int.mul_zero,Int.add_zero] at e
      exact e
  obtain ⟨k,f⟩ := g.cyclic v m.live
  exact f (all k)

theorem separation {s t E : Int} {u v : I → Int} (a : g.Mode s E u) (b : g.Mode t E v) :
    s = t := by
  have flip : pair g.xs v u = pair g.xs u v := by simp only [pair,Int.mul_comm]
  have e := a.equation v
  rw [g.symmetric,flip,Int.mul_assoc s] at e
  have f := b.equation u
  rw [Int.mul_assoc t,Int.mul_comm (g.amp u)] at f
  have z : (s-t)*(g.amp v*g.amp u) = 0 := by rw [Int.sub_mul]; omega
  rw [Int.mul_eq_zero,Int.mul_eq_zero] at z
  exact Int.sub_eq_zero.mp (z.resolve_right (fun h => h.elim (g.visible b) (g.visible a)))

end OrderBlock
end Waiting
