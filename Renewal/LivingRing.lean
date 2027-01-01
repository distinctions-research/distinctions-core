module

public import Turnover

@[expose] public section

/-!
# Repeated turnover on a ring with one vacancy

There are n+2 stations in cyclic order. Coordinates move with the vacancy.
In each round the vacant station 0 receives a job, station 1 gives up a
slot, and stations 2 through n+1 retain their roles. Relabel by subtracting
one modulo n+2. The only station allowed to redraw its order is the one
that has just become vacant. The two-cut capacity test is imposed on
lists of *roles*, before any matching is chosen.

The word of departure signs completely describes the orders. At full
capacity it repeats every n+1 rounds, whereas the vacancy takes n+2
rounds to return. Consequently a profile that also repeats after one
tour is uniform. If vacant stations can redraw for free, mixed signs
may instead persist forever at full capacity. No payload trajectory,
storage Hamiltonian or autonomous vacancy generator is assumed.
-/
namespace LivingRing

abbrev Orders := Nat → Nat → Bool
abbrev Word := Nat → Bool

def background (n : Nat) := (List.range n).map (· + 2)

def plusCount (s : Nat → Bool) (xs : List Nat) := xs.countP s
def minusCount (s : Nat → Bool) (xs : List Nat) := xs.countP (fun i => !(s i))

/-- Allow at most k excess demands on each physical cut. -/
def capacity (n : Nat) (s : Orders) (t k : Nat) :=
  let dep := 1 :: background n
  let arr := 0 :: background n
  Turnover.Fits (n+1+k)
    (plusCount (s t) dep) (minusCount (s t) dep)
    (plusCount (s t) arr) (minusCount (s t) arr)

def change (a b : Bool) : Nat := if a = b then 0 else 1

theorem sign_totals (s : Nat → Bool) (xs : List Nat) :
    plusCount s xs + minusCount s xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold plusCount minusCount at *
    cases e : s i <;> simp [e] <;> omega

/-- The literal count of the two banks gives the precise slack needed
for one step. No order is assigned to an individual job. -/
theorem capacity_iff (n : Nat) (s : Orders) (t k : Nat) :
    capacity n s t k ↔ change (s t 1) (s t 0) ≤ k := by
  have h := sign_totals (s t) (background n)
  have len : (background n).length = n := by simp [background]
  rw [len] at h
  unfold plusCount minusCount at h
  cases a : s t 1 <;> cases b : s t 0 <;>
    simp [capacity,Turnover.Fits,plusCount,minusCount,a,b,change] <;> omega

/-- Only occupied stations keep their order across the round boundary.
The former vacancy is now the last occupied station. -/
structure Retains (n : Nat) (s : Orders) : Prop where
  middle : ∀ t i, i < n → s (t+1) (i+1) = s t (i+2)
  last : ∀ t, s (t+1) (n+1) = s t 0

def word (s : Orders) (t : Nat) := s t 1
def perfect (n : Nat) (s : Orders) := ∀ t, capacity n s t 0
def repeats (w : Word) (p : Nat) := ∀ t, w (t+p) = w t

/-- Redraws compare the same station just before and after it empties. -/
def redraw (s : Orders) (t : Nat) := change (s t 1) (s (t+1) 0)

variable {n : Nat} {s : Orders}

theorem read_slot (h : Retains n s) (t i : Nat) (hi : i ≤ n) :
    s t (i+1) = word s (t+i) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    rw [← h.middle t i hi,ih (t+1) (by omega),show t+1+i=t+(i+1) by omega]

theorem read_vacancy (h : Retains n s) (t : Nat) :
    s t 0 = word s (t+(n+1)) := by
  rw [← h.last t,read_slot h _ _ (Nat.le_refl _),show t+1+n=t+(n+1) by omega]

theorem shortfall (h : Retains n s) (t k : Nat) :
    capacity n s t k ↔ change (word s t) (word s (t+(n+1))) ≤ k := by
  rw [capacity_iff,read_vacancy h]
  rfl

theorem redraw_exact (h : Retains n s) (t : Nat) :
    redraw s t = change (word s t) (word s (t+(n+2))) := by
  rw [redraw,read_vacancy h,show t+1+(n+1)=t+(n+2) by omega]
  rfl

theorem zero_change (a b : Bool) : change a b = 0 ↔ a = b := by
  cases a <;> cases b <;> decide

/-- A complete criterion, including the transient rounds. -/
theorem service_period (h : Retains n s) : perfect n s ↔ repeats (word s) (n+1) := by
  simp only [perfect,shortfall h,Nat.le_zero,zero_change,repeats]
  exact ⟨fun p t => (p t).symm,fun p t => (p t).symm⟩

def arrange (n : Nat) (w : Word) (t : Nat) : Nat → Bool
  | 0 => w (t+(n+1))
  | i+1 => w (t+i)

theorem arrange_retains (n : Nat) (w : Word) : Retains n (arrange n w) := by
  constructor
  · intro t i _
    simp only [arrange,show t+1+i=t+(i+1) by omega]
  · intro t
    simp only [arrange,show t+1+n=t+(n+1) by omega]

theorem arrange_word (n : Nat) (w : Word) : word (arrange n w) = w := rfl

theorem classify_orders (h : Retains n s) (t j : Nat) (hj : j ≤ n+1) :
    s t j = arrange n (word s) t j := by
  cases j with
  | zero => exact read_vacancy h t
  | succ j => exact read_slot h t j (by omega)

theorem realize_word (n : Nat) (w : Word) (p : repeats w (n+1)) :
    ∃ a, Retains n a ∧ perfect n a ∧ word a = w := by
  have h := arrange_retains n w
  exact ⟨_,h,(service_period h).mpr p,rfl⟩

/-- A successful step forces the empty station's new order to match the
next donor. This determines the entire physical update on the ring. -/
theorem forced_redraw (h : Retains n s) (p : perfect n s) (t : Nat) :
    s (t+1) 0 = s (t+1) 1 ∧
    (∀ i, i < n → s (t+1) (i+1) = s t (i+2)) ∧ s (t+1) (n+1) = s t 0 := by
  have e := (capacity_iff _ _ _ _).mp (p (t+1))
  exact ⟨((zero_change _ _).mp (Nat.eq_zero_of_le_zero e)).symm,h.middle t,h.last t⟩

theorem redraw_on_success (h : Retains n s) (p : perfect n s) (t : Nat) :
    redraw s t = change (word s t) (word s (t+1)) := by
  rw [redraw,(forced_redraw h p t).1]
  rfl

def mixed (w : Word) := ∃ i j, w i ≠ w j

theorem one_period_uniform {w : Word} (p : repeats w 1) (t : Nat) : w t = w 0 := by
  induction t with
  | zero => rfl
  | succ t ih => exact (p t).trans ih

/-- Returning the working orders after one full tour forces one order
at every station in every round. Only the departure order needs to recur. -/
theorem tour_consensus (h : Retains n s) (p : perfect n s)
    (tour : repeats (word s) (n+2)) (t j : Nat) (hj : j ≤ n+1) :
    s t j = s 0 1 := by
  have unit : repeats (word s) 1 := by
    intro i
    have a := (service_period h).mp p (i+1)
    rw [show i+1+(n+1)=i+(n+2) by omega] at a
    exact a.symm.trans (tour i)
  rw [classify_orders h t j hj]
  cases j <;> exact one_period_uniform unit _

/-- For every nontrivial ring the endogenous update admits a mixed
orbit. A single positive role among otherwise negative ones suffices. -/
def pulse (n : Nat) (t : Nat) : Bool := decide (t % (n+1) = 0)

theorem pulse_repeats (n : Nat) : repeats (pulse n) (n+1) := by
  intro t
  simp [pulse,Nat.add_mod_right]

theorem pulse_mixed (hn : 0 < n) : mixed (pulse n) := by
  refine ⟨0,1,?_⟩
  simp [pulse,Nat.mod_eq_of_lt (show 1<n+1 by omega)]

theorem mixed_service (hn : 0 < n) :
    ∃ a, Retains n a ∧ perfect n a ∧ mixed (word a) :=
  ⟨arrange n (pulse n),arrange_retains n _,
    (service_period (arrange_retains n _)).mpr (pulse_repeats n),pulse_mixed hn⟩

end LivingRing
