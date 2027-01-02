module

public import Std

@[expose] public section

namespace ReturnHome18.Response
open Lean.Grind
set_option maxHeartbeats 1000000
structure Space (K V : Type) [Field K] where
  z : V
  plus : V → V → V
  dot : V → V → K
  l : ∀ x, dot z x = 0
  r : ∀ x, dot x z = 0
  dist : ∀ x y v, dot x (plus y v) = dot x y + dot x v
  definite : ∀ x, dot x x = 0 → x = z

variable {K V : Type} [Field K] (s : Space K V)
def Skew (D : V → V) : Prop := ∀ x y, s.dot x (D y) = -(s.dot (D x) y)
def it (D : V → V) (w : V) : Nat → V
  | 0 => w
  | n+1 => D (it D w n)
def terms : List ((V → V) × V) → V
  | [] => s.z
  | (D,c)::xs => s.plus (D c) (terms xs)

theorem null_pair (xs : List ((V → V) × V)) (w : V)
    (ha : ∀ p ∈ xs, Skew s p.1)
    (hb : ∀ p ∈ xs, p.1 w = s.z) : s.dot w (terms s xs) = 0 := by
  induction xs with
  | nil => exact s.r w
  | cons p tail ih =>
    obtain ⟨D,c⟩ := p
    have hsk : Skew s D := ha (D,c) (by simp)
    have hz : D w = s.z := hb (D,c) (by simp)
    have hi := ih (fun p hp => ha p (by simp [hp])) (fun p hp => hb p (by simp [hp]))
    rw [terms, s.dist, hsk, hz, s.l, hi]
    grind

theorem compares (xs : List ((V → V) × V)) (w : V)
    (ha : ∀ p ∈ xs, Skew s p.1) (hw : w = terms s xs) (hn : w ≠ s.z) :
    ∃ p ∈ xs, p.1 w ≠ s.z := by
  apply Classical.byContradiction
  intro h
  have hb : ∀ p ∈ xs, p.1 w = s.z :=
    fun p hp => Classical.byContradiction (fun he => h ⟨p,hp,he⟩)
  have ht := null_pair s xs w ha hb
  rw [←hw] at ht
  exact hn (s.definite w ht)

theorem square (D : V → V) (hs : Skew s D) (v : V)
    (h : D (D v) = s.z) : D v = s.z := by
  have he := hs v (D v)
  rw [h, s.r] at he
  exact s.definite _ (by grind)

theorem remains (D : V → V) (hs : Skew s D) (w : V)
    (h : D w ≠ s.z) (n : Nat) : D (it D w n) ≠ s.z := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun e => ih (square s D hs (it D w n) e)

theorem shift (D : V → V) (w : V) (n : Nat) :
    it D w (n+1) = it D (D w) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg D ih

theorem readback (D : V → V) (hs : Skew s D) (w : V) (m : Nat) :
    s.dot w (it D w (m+m)) =
      (-1:K)^m * s.dot (it D w m) (it D w m) := by
  induction m generalizing w with
  | zero => simp [it]; grind
  | succ m ih =>
    rw [show m+1+(m+1)=m+m+1+1 by omega, it,
        hs, shift D w (m+m), ih (D w), shift D w m]
    grind

theorem usable (D : V → V) (hs : Skew s D) (w : V)
    (h : D w ≠ s.z) (m : Nat) :
    s.dot w (it D w ((m+1)+(m+1))) ≠ 0 := by
  induction m generalizing w with
  | zero =>
    rw [readback s D hs]
    have hn : s.dot (D w) (D w) ≠ 0 := fun e => h (s.definite _ e)
    simp only [it]
    grind
  | succ m ih =>
    rw [show m+1+1+(m+1+1)=m+1+(m+1)+1+1 by omega, it, hs, shift D w (m+1+(m+1))]
    have hx := ih (D w) (fun e => h (square s D hs w e))
    grind

theorem hierarchy (xs : List ((V → V) × V)) (w : V)
    (ha : ∀ p ∈ xs, Skew s p.1) (hw : w = terms s xs) (hn : w ≠ s.z) :
    ∃ p ∈ xs, p.1 w ≠ s.z ∧
      ∀ m : Nat, s.dot w (it p.1 w ((m+1)+(m+1))) ≠ 0 := by
  obtain ⟨p,hp,h⟩ := compares s xs w ha hw hn
  exact ⟨p,hp,h,usable s p.1 (ha p hp) w h⟩

#print axioms null_pair
#print axioms compares
#print axioms square
#print axioms remains
#print axioms shift
#print axioms readback
#print axioms usable
#print axioms hierarchy
end ReturnHome18.Response
