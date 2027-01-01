module

public import Std

@[expose] public section

/-!
The flight count and historical coverage on a ring.

The abstract step advances one job of each direction by one hop. Job identities
are list positions; no distinguished starting site, distribution or order of
selection is assumed. The bound counts successful steps. If steps can fail or
reverse a job, the resulting log must independently satisfy the premises.

The final section also checks the local slot permutation. Its C slots denote
encounter locations. The momentum flip of the carriers is a separate operation.
-/

namespace Distinctions.Observer.ReturnFlight

variable {n : Nat}

/-- Starting coordinate and number of completed hops. -/
structure Job (n : Nat) where
  start : Fin n
  hops  : Nat

/-- False uses the reflected coordinate, so either direction adds one in its
own coordinates. -/
def axis (n : Nat) (forward : Bool) (x : Nat) : Nat :=
  if forward then x else n - 1 - x

theorem axis_lt (forward : Bool) {x : Nat} (hx : x < n) :
    axis n forward x < n := by
  cases forward <;> simp [axis] <;> omega

theorem axis_twice (forward : Bool) {x : Nat} (hx : x < n) :
    axis n forward (axis n forward x) = x := by
  cases forward <;> simp [axis] <;> omega

def site (forward : Bool) (s : Fin n) (h : Nat) : Nat :=
  axis n forward ((axis n forward s.val + h) % n)

theorem site_start (forward : Bool) (s : Fin n) :
    site forward s 0 = s.val := by
  unfold site
  rw [Nat.add_zero, Nat.mod_eq_of_lt (axis_lt forward s.isLt),
      axis_twice forward s.isLt]

theorem site_succ (forward : Bool) (s : Fin n) (h : Nat) :
    site forward s (h+1) = axis n forward ((axis n forward (site forward s h) + 1) % n) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s.val) s.isLt
  unfold site
  rw [axis_twice forward (Nat.mod_lt _ hn), Nat.mod_add_mod, Nat.add_assoc]

/-- A clockwise segment of n−1 hops, including the starting site, visits each
residue. An explicit witness is the clockwise difference. -/
theorem wrap_visit {s v : Nat} (hs : s < n) (hv : v < n) :
    ∃ j, j < n ∧ (s+j) % n = v := by
  by_cases h : s ≤ v
  · refine ⟨v-s, by omega, ?_⟩
    rw [show s+(v-s) = v by omega, Nat.mod_eq_of_lt hv]
  · refine ⟨v+n-s, by omega, ?_⟩
    rw [show s+(v+n-s) = v+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

def Covers (forward : Bool) (x : Job n) : Prop :=
  ∀ v : Fin n, ∃ j, j ≤ x.hops ∧ site forward x.start j = v.val

theorem covers_of_hops (forward : Bool) (x : Job n) (h : n-1 ≤ x.hops) :
    Covers forward x := by
  intro v
  obtain ⟨j, hj, he⟩ := wrap_visit (axis_lt forward x.start.isLt) (axis_lt forward v.isLt)
  refine ⟨j, by omega, ?_⟩
  unfold site
  rw [he, axis_twice forward v.isLt]

theorem shift_injective {s i j : Nat} (hs : s < n) (hi : i < n) (hj : j < n)
    (h : (s+i) % n = (s+j) % n) : i = j := by
  by_cases a : s+i < n
  · rw [Nat.mod_eq_of_lt a] at h
    by_cases b : s+j < n
    · rw [Nat.mod_eq_of_lt b] at h
      omega
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt b), Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt a), Nat.mod_eq_of_lt (by omega)] at h
    by_cases b : s+j < n
    · rw [Nat.mod_eq_of_lt b] at h
      omega
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt b), Nat.mod_eq_of_lt (by omega)] at h
      omega

theorem site_injective (forward : Bool) (s : Fin n) {i j : Nat}
    (hi : i < n) (hj : j < n) (h : site forward s i = site forward s j) : i = j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s.val) s.isLt
  have h' := congrArg (axis n forward) h
  unfold site at h'
  rw [axis_twice forward (Nat.mod_lt _ hn), axis_twice forward (Nat.mod_lt _ hn)] at h'
  exact shift_injective (axis_lt forward s.isLt) hi hj h'

theorem covers_iff (forward : Bool) (x : Job n) :
    Covers forward x ↔ n-1 ≤ x.hops := by
  constructor
  · intro covers
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le x.start.val) x.start.isLt
    have hlast : site forward x.start (n-1) < n := axis_lt forward (Nat.mod_lt _ hn)
    obtain ⟨j,hj,he⟩ := covers ⟨_, hlast⟩
    change site forward x.start j = site forward x.start (n-1) at he
    by_cases full : n-1 ≤ x.hops
    · exact full
    · have eq := site_injective forward x.start (by omega : j < n) (by omega) he
      omega
  · exact covers_of_hops forward x

/-- Exactly one list element advances by one, every other element stays put. -/
inductive One : List (Job n) → List (Job n) → Prop where
  | here (x : Job n) (xs : List (Job n)) :
      One (x :: xs) ({x with hops := x.hops + 1} :: xs)
  | there (x : Job n) {xs ys : List (Job n)} :
      One xs ys → One (x :: xs) (x :: ys)

def moves : List (Job n) → Nat
  | [] => 0
  | x :: xs => x.hops + moves xs

theorem One.account {p q : List (Job n)} (h : One p q) :
    q.length = p.length ∧ moves q = moves p + 1 := by
  induction h with
  | here x xs =>
    constructor
    · rfl
    · change (x.hops + 1) + moves xs = x.hops + moves xs + 1
      omega
  | there x h ih =>
    constructor
    · simp only [List.length_cons, ih.left]
    · rw [moves, moves, ih.right, Nat.add_assoc]

def initial (s : List (Fin n)) : List (Job n) := s.map (fun i => ⟨i,0⟩)

theorem initial_moves (s : List (Fin n)) : moves (initial s) = 0 := by
  induction s with
  | nil => rfl
  | cons x xs ih => simpa [initial, moves] using ih

/-- Start with n protected jobs in all. At each counted encounter one job
from each direction advances. List membership fixes its direction. -/
inductive Run : Nat → List (Job n) → List (Job n) → Prop where
  | beginAt (p q : List (Fin n)) (size : p.length + q.length = n) :
      Run 0 (initial p) (initial q)
  | advance {j : Nat} {p q p' q' : List (Job n)} :
      Run j p q → One p p' → One q q' → Run (j+1) p' q'

theorem Run.account {j : Nat} {p q : List (Job n)} (h : Run j p q) :
    p.length + q.length = n ∧ moves p = j ∧ moves q = j := by
  induction h with
  | beginAt p q size =>
    refine ⟨?_, initial_moves p, initial_moves q⟩
    simpa [initial] using size
  | advance _ hp hq ih =>
    obtain ⟨lp, vp⟩ := hp.account
    obtain ⟨lq, vq⟩ := hq.account
    rw [lp, lq, vp, vq, ih.right.left, ih.right.right]
    exact ⟨ih.left, rfl, rfl⟩

def Traveler (forward : Bool) (p : List (Job n)) : Prop :=
  ∃ x ∈ p, Covers forward x

theorem bound_of_none (hn : 2 ≤ n) (forward : Bool) (p : List (Job n))
    (h : ¬ Traveler forward p) :
    moves p ≤ p.length * (n-2) := by
  induction p with
  | nil => simp [moves]
  | cons x xs ih =>
    have hx : x.hops ≤ n-2 := by
      by_cases hbig : n-1 ≤ x.hops
      · exact (h ⟨x, by simp, covers_of_hops forward x hbig⟩).elim
      · omega
    have hb : ¬ Traveler forward xs := by
      rintro ⟨y,hy,hc⟩
      exact h ⟨y, List.mem_cons_of_mem x hy, hc⟩
    have hxs := ih hb
    rw [moves, List.length_cons, Nat.succ_mul]
    omega

theorem direction_forced (hn : 2 ≤ n) (forward : Bool) (p : List (Job n))
    (h : p.length * (n-2) < moves p) : Traveler forward p := by
  induction p with
  | nil => simp [moves] at h
  | cons x xs ih =>
    by_cases big : n-1 ≤ x.hops
    · exact ⟨x, by simp, covers_of_hops forward x big⟩
    · rw [moves, List.length_cons, Nat.succ_mul] at h
      obtain ⟨y, hy, hc⟩ := ih (by omega)
      exact ⟨y, List.mem_cons_of_mem x hy, hc⟩

theorem Run.ring_forced (hn : 2 ≤ n) {j : Nat} {p q : List (Job n)}
    (h : Run j p q) (many : n * (n-2) < 2*j) :
    Traveler true p ∨ Traveler false q := by
  obtain ⟨size, hp, hq⟩ := h.account
  have budget : p.length * (n-2) + q.length * (n-2) = n * (n-2) := by
    rw [← Nat.add_mul, size]
  by_cases x : p.length * (n-2) < j
  · exact Or.inl (direction_forced hn true p (by omega))
  · exact Or.inr (direction_forced hn false q (by omega))

theorem Run.minority_forced (hn : 2 ≤ n) {j : Nat} {p q : List (Job n)}
    (h : Run j p q) (many : min p.length q.length * (n-2) < j) :
    Traveler true p ∨ Traveler false q := by
  obtain ⟨_, hp, hq⟩ := h.account
  by_cases k : p.length ≤ q.length
  · rw [Nat.min_eq_left k] at many
    exact Or.inl (direction_forced hn true p (by omega))
  · rw [Nat.min_eq_right (by omega)] at many
    exact Or.inr (direction_forced hn false q (by omega))

theorem Run.no_traveler_cap (hn : 2 ≤ n) {j : Nat} {p q : List (Job n)}
    (h : Run j p q) (hp : ¬ Traveler true p) (hq : ¬ Traveler false q) :
    j ≤ min p.length q.length * (n-2) ∧ 2*j ≤ n*(n-2) := by
  constructor
  · apply Nat.le_of_not_gt
    intro many
    exact (h.minority_forced hn many).elim hp hq
  · apply Nat.le_of_not_gt
    intro many
    exact (h.ring_forced hn many).elim hp hq

inductive Slot where
  | iL | iR | oL | oR | cL | cR
open Slot

def collision : Slot → Slot
  | iL => oR
  | iR => oL
  | oL => cL
  | oR => cR
  | cL => iL
  | cR => iR

def reverse : Slot → Slot
  | iL => oL
  | iR => oR
  | oL => iL
  | oR => iR
  | cL => cL
  | cR => cR

theorem reversed_twice (s : Slot) : reverse (reverse s) = s := by
  cases s <;> rfl

theorem backward_after_forward (s : Slot) :
    reverse (collision (reverse (collision s))) = s := by
  cases s <;> rfl

theorem forward_after_backward (s : Slot) :
    collision (reverse (collision (reverse s))) = s := by
  cases s <;> rfl

theorem six_returns (s : Slot) :
    collision (collision (collision (collision (collision (collision s))))) = s := by
  cases s <;> rfl

theorem no_short_return (s : Slot) :
    collision s ≠ s ∧ collision (collision s) ≠ s ∧
    collision (collision (collision s)) ≠ s ∧
    collision (collision (collision (collision s))) ≠ s ∧
    collision (collision (collision (collision (collision s)))) ≠ s := by
  cases s <;> simp [collision]

end Distinctions.Observer.ReturnFlight
