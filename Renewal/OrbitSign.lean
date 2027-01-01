module

public import Lifetime

@[expose] public section

/-!
# Where the sign is written

The plane bits are part of the two current vector arguments. d is
the second index minus the first, lifted from a cycle of length 2m.
All scores below are signs, including zero for perpendicular planes.
No decision is taken on a rounded trigonometric value.
-/
namespace OrbitSign
open Seed
variable {m : Int}

def side (m d : Int) := if d % (2*m) < m then (1:Int) else -1

theorem pm (m d : Int) : side m d = 1 ∨ side m d = -1 := by
  unfold side; split <;> omega

theorem wrap (m d : Int) : side m (d+2*m) = side m d := by
  simp [side,Int.add_emod_right]

theorem antipode (hm : 0 < m) (d : Int) : side m (d+m) = -side m d := by
  have a := Int.emod_nonneg d (show 2*m ≠ 0 by omega)
  have b := Int.emod_lt_of_pos d (show 0 < 2*m by omega)
  unfold side
  rw [← Int.emod_add_emod]
  by_cases h : d%(2*m) < m
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega
  · rw [show d%(2*m)+m = d%(2*m)-m+2*m by omega,Int.add_emod_right,
      Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega

theorem back (hm : 0 < m) (d : Int) : side m (d-m) = -side m d := by
  have h := antipode hm (d-m)
  rw [Int.sub_add_cancel] at h
  omega

theorem mirror (hm : 0 < m) (d : Int) : side m (m-1-d) = side m d := by
  have a := Int.emod_nonneg d (show 2*m ≠ 0 by omega)
  have b := Int.emod_lt_of_pos d (show 0 < 2*m by omega)
  have r : (m-1-d)%(2*m) = (m-1-d%(2*m))%(2*m) := by
    rw [Int.sub_emod,Int.sub_emod (m-1) (d%(2*m)),Int.emod_emod]
  unfold side
  rw [r]
  by_cases h : d%(2*m) < m
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega
  · rw [← Int.add_emod_right (a:=m-1-d%(2*m)),Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega

structure Pair where
  u : Bool
  v : Bool
  d : Int

def g (m : Int) (x : Pair) := if x.u == x.v then side m x.d else 0
def h (m : Int) (x : Pair) :=
  if x.u == x.v then 0 else if x.u then -side m x.d else side m x.d

def flip (m : Int) (x : Pair) : Pair :=
  ⟨x.u,x.v,(x.d + if x.v then m else 0) - if x.u then m else 0⟩

def use (m : Int) (left : Bool) (x : Pair) : Pair :=
  if left then ⟨!x.u,x.v,m-1-(x.d - if x.u then m else 0)⟩
  else ⟨x.u,!x.v,m-1-(x.d + if x.v then m else 0)⟩

def revise (k : Int) (x : Pair) := {x with d := x.d+k}

theorem clock (hm : 0 < m) (x : Pair) (s : Bool) :
    g m (use m s x) = (if s then h m x else -h m x) ∧
    h m (use m s x) = (if s then -g m x else g m x) := by
  rcases x with ⟨u,v,d⟩
  cases u <;> cases v <;> cases s <;>
    simp [g,h,use,mirror hm,antipode hm,back hm]

theorem odd (hm : 0 < m) (x : Pair) :
    g m (flip m x) = g m x ∧ h m (flip m x) = -h m x := by
  rcases x with ⟨u,v,d⟩
  cases u <;> cases v <;> simp [g,h,flip,antipode hm,back hm]

def edit (m : Int) (s : Bool) (x : Pair) :=
  let raw := g m (use m s x) - g m x
  if s then raw else -raw

theorem start (hm : 0 < m) (x : Pair) (s : Bool) (r : x.u = x.v) :
    edit m s x = h m (use m s x) ∧ h m (use m s x) ≠ 0 := by
  have a : h m x = 0 := by simp [h,r]
  have b : g m x ≠ 0 := by simp [g,r,side]; split <;> decide
  unfold edit
  rw [(clock hm x s).1,(clock hm x s).2]
  cases s <;> simp [a,b]

theorem finish (hm : 0 < m) (x : Pair) (s : Bool) (r : x.u ≠ x.v) :
    edit m s x = h m x ∧ g m (use m s x) ≠ 0 := by
  have a : g m x = 0 := by simp [g,r]
  have b : h m x ≠ 0 := by
    have k := pm m x.d
    simp [h,r]; split <;> omega
  unfold edit
  rw [(clock hm x s).1]
  cases s <;> simp [a,b]

theorem write_read (hm : 0 < m) (x : Pair) (s t : Bool) (r : x.u = x.v) (k : Int) :
    edit m t (revise k (use m s x)) = edit m s x ↔
      side m ((use m s x).d+k) = side m (use m s x).d := by
  have b : (use m s x).u ≠ (use m s x).v := by
    cases s <;> simp [use,r]
  rw [(start hm x s r).1,(finish hm (revise k (use m s x)) t b).1]
  simp [revise,h,b]
  by_cases e : (use m s x).u = true <;> simp [e]

end OrbitSign
