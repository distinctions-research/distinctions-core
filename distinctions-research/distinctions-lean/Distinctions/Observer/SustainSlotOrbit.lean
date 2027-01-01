module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# The two alternating orbits

A slot is addressed by spatial rank and side. The two interchanges at
a cut reverse the side while changing rank by one. Read the side in a
coordinate system that reverses at odd ranks. It is then constant along
the entire orbit.
-/

namespace Distinctions.Observer.SustainSlot

open Relation
abbrev Slot (n : ℕ) := Fin n × Bool

structure Cut (n : ℕ) where
  left : Fin n
  right : Fin n
  adjacent : right.val = left.val + 1

variable {n : ℕ}

def orient (i : Fin n) (b : Bool) : Bool :=
  if i.val % 2 = 0 then b else !b

def stripe (v : Slot n) : Bool := orient v.1 v.2

def site (c : Bool) (i : Fin n) : Slot n := (i, orient i c)

theorem site_stripe (v : Slot n) : site (stripe v) v.1 = v := by
  rcases v with ⟨i,b⟩
  simp only [site, stripe, orient]
  split <;> simp

theorem stripe_site (c : Bool) (i : Fin n) : stripe (site c i) = c := by
  simp only [site, stripe, orient]
  split <;> simp

theorem adjacent_side (k : Cut n) (b : Bool) :
    orient k.right b = !orient k.left b := by
  unfold orient
  have := k.adjacent
  split <;> split <;> first | omega | simp

/-- Both pairs are interchanged at a single cut. -/
def turn (k : Cut n) (v : Slot n) : Slot n :=
  site (stripe v) (Equiv.swap k.left k.right v.1)

theorem turn_left (k : Cut n) (b : Bool) : turn k (k.left, b) = (k.right, !b) := by
  simp only [turn, Equiv.swap_apply_left, site, stripe, adjacent_side]
  unfold orient
  split <;> simp

theorem turn_right (k : Cut n) (b : Bool) : turn k (k.right, b) = (k.left, !b) := by
  simp only [turn, Equiv.swap_apply_right, site, stripe, adjacent_side]
  unfold orient
  split <;> simp

theorem turn_elsewhere (k : Cut n) {v : Slot n} (hl : v.1 ≠ k.left) (hr : v.1 ≠ k.right) :
    turn k v = v := by
  rw [turn, Equiv.swap_apply_of_ne_of_ne hl hr, site_stripe]

theorem turn_stripe (k : Cut n) (v : Slot n) : stripe (turn k v) = stripe v :=
  stripe_site _ _

theorem turn_twice (k : Cut n) (v : Slot n) : turn k (turn k v) = v := by
  change site (stripe (turn k v)) (Equiv.swap k.left k.right (turn k v).1) = v
  rw [turn_stripe]
  exact (congrArg (site (stripe v)) (Equiv.swap_apply_self k.left k.right v.1)).trans
    (site_stripe v)

/-- Interchange only the pair whose left endpoint has side b. -/
def swapPair (k : Cut n) (b : Bool) (v : Slot n) : Slot n :=
  if stripe v = orient k.left b then turn k v else v

theorem swapPair_left (k : Cut n) (b : Bool) : swapPair k b (k.left,b) = (k.right,!b) := by
  rw [swapPair, if_pos (show stripe (k.left,b) = orient k.left b from rfl), turn_left]

theorem swapPair_right (k : Cut n) (b : Bool) : swapPair k b (k.right,!b) = (k.left,b) := by
  have h : stripe (k.right,!b) = orient k.left b := by
    rw [← turn_left k b, turn_stripe]
    rfl
  rw [swapPair, if_pos h, turn_right, Bool.not_not]

theorem both_pairs (k : Cut n) (v : Slot n) :
    swapPair k true (swapPair k false v) = turn k v := by
  have ne : orient k.left false ≠ orient k.left true := by unfold orient; split <;> decide
  unfold swapPair
  split
  · rename_i h
    rw [turn_stripe, h, if_neg ne]
  · rename_i h
    have e : stripe v = orient k.left true := by
      cases a : stripe v <;> cases b : orient k.left false <;> cases c : orient k.left true <;>
        simp_all
    rw [if_pos e]

def Walk (u v : Slot n) : Prop :=
  ReflTransGen (fun p q : Slot n => ∃ k : Cut n, turn k p = q) u v

theorem walk_preserves {u v : Slot n} (h : Walk u v) : stripe u = stripe v := by
  induction h with
  | refl => rfl
  | tail _ e ih =>
    obtain ⟨k,rfl⟩ := e
    exact ih.trans (turn_stripe k _).symm

theorem walk_from_start (c : Bool) (z : 0 < n) (i : ℕ) (hi : i < n) :
    Walk (site c ⟨0,z⟩) (site c ⟨i,hi⟩) ∧ Walk (site c ⟨i,hi⟩) (site c ⟨0,z⟩) := by
  induction i with
  | zero => exact ⟨.refl,.refl⟩
  | succ i ih =>
    have small : i < n := by omega
    let k : Cut n := ⟨⟨i,small⟩,⟨i+1,hi⟩,rfl⟩
    have step : turn k (site c k.left) = site c k.right := by
      rw [turn, stripe_site]
      exact congrArg (site c) (Equiv.swap_apply_left _ _)
    have back : turn k (site c k.right) = site c k.left := by
      rw [← step, turn_twice]
    obtain ⟨f,b⟩ := ih small
    exact ⟨ReflTransGen.tail f ⟨k,step⟩, ReflTransGen.head ⟨k,back⟩ b⟩

theorem alternating_orbit (u v : Slot n) : Walk u v ↔ stripe u = stripe v := by
  refine ⟨walk_preserves, fun e => ?_⟩
  have z : 0 < n := Nat.zero_lt_of_lt u.1.isLt
  have start := (walk_from_start (stripe u) z _ u.1.isLt).2
  have dest := (walk_from_start (stripe v) z _ v.1.isLt).1
  rw [show (⟨u.1.val, u.1.isLt⟩ : Fin n) = u.1 from rfl, site_stripe, e] at start
  rw [show (⟨v.1.val, v.1.isLt⟩ : Fin n) = v.1 from rfl, site_stripe] at dest
  exact ReflTransGen.trans start dest

/-- Spatial rank uniquely labels every reachable slot. -/
def orbitEquiv (u : Slot n) : Fin n ≃ {v : Slot n // Walk u v} where
  toFun i := ⟨site (stripe u) i, (alternating_orbit _ _).mpr (stripe_site _ _).symm⟩
  invFun v := v.val.1
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    change site (stripe u) v.val.1 = v.val
    rw [walk_preserves v.property, site_stripe]

theorem orbit_size (u : Slot n) : Nat.card {v : Slot n // Walk u v} = n := by
  rw [← Nat.card_congr (orbitEquiv u), Nat.card_eq_fintype_card, Fintype.card_fin]

end Distinctions.Observer.SustainSlot
