module

public import Std

@[expose] public section

/-!
# The returning square

With n≥2 each proper half-pair has a retained sign at the seam and two
distinct moving witnesses on the exterior paths of the square. Inside,
an aligned comparator contributes i q. We count these factors and check
the reciprocal slot overlap over integers, so clearing denominators also
covers rational couplings. The last section checks the finite sum in the
classical capacity argument. This file does not prove the Hamiltonian
reduction, complex channel bounds or infinite-system dynamics.
-/

namespace LastRepair

/-! ## Geometry. The top and right edges have coordinate k=n−1.
Only the endpoint hypotheses are needed for the two path witnesses. -/
abbrev Occupied := Nat → Nat → Prop
structure Link where
  east : Bool
  x : Nat
  y : Nat
  deriving DecidableEq

def live (k : Nat) (s : Occupied) (l : Link) : Prop :=
  s l.x l.y ∧
  if l.east then l.x < k ∧ l.y ≤ k ∧ ¬s (l.x+1) l.y
  else l.y < k ∧ l.x ≤ k ∧ ¬s l.x (l.y+1)

def lower (k : Nat) (l : Link) : Prop :=
  if l.east then l.y = 0 else l.x = k

def upper (k : Nat) (l : Link) : Prop :=
  if l.east then l.y = k else l.x = 0

theorem first_gap (s : Nat → Prop) (k : Nat) (a : s 0) (b : ¬s k) :
    ∃ x, x < k ∧ s x ∧ ¬s (x+1) := by
  induction k with
  | zero => exact False.elim (b a)
  | succ k ih =>
    by_cases c : s k
    · exact ⟨k, Nat.lt_succ_self k,c,b⟩
    · obtain ⟨x,e,t,u⟩ := ih c
      exact ⟨x,by omega,t,u⟩

theorem lower_witness (k : Nat) (s : Occupied) (a : s 0 0) (b : ¬s k k) :
    ∃ l, live k s l ∧ lower k l := by
  by_cases h : s k 0
  · obtain ⟨y,e,t,u⟩ := first_gap (s k) k h b
    exact ⟨⟨false,k,y⟩,⟨t,e,Nat.le_refl k,u⟩,rfl⟩
  · obtain ⟨x,e,t,u⟩ := first_gap (fun i => s i 0) k a h
    exact ⟨⟨true,x,0⟩,⟨t,e,Nat.zero_le k,u⟩,rfl⟩

theorem upper_witness (k : Nat) (s : Occupied) (a : s 0 0) (b : ¬s k k) :
    ∃ l, live k s l ∧ upper k l := by
  by_cases h : s 0 k
  · obtain ⟨x,e,t,u⟩ := first_gap (fun i => s i k) k h b
    exact ⟨⟨true,x,k⟩,⟨t,e,Nat.le_refl k,u⟩,rfl⟩
  · obtain ⟨y,e,t,u⟩ := first_gap (s 0) k a h
    exact ⟨⟨false,0,y⟩,⟨t,e,Nat.zero_le k,u⟩,rfl⟩

theorem disjoint_paths (k : Nat) (pos : 0 < k) (l : Link)
    (h : lower k l) (g : upper k l) : False := by
  unfold lower at h
  unfold upper at g
  cases z : l.east <;> simp [z] at h g <;> omega

theorem two_moving (k : Nat) (pos : 0 < k) (s : Occupied)
    (a : s 0 0) (b : ¬s k k) :
    ∃ l r, live k s l ∧ live k s r ∧ l ≠ r := by
  obtain ⟨l,h,c⟩ := lower_witness k s a b
  obtain ⟨r,g,e⟩ := upper_witness k s a b
  refine ⟨l,r,h,g,?_⟩
  intro f
  subst r
  exact disjoint_paths k pos l c e

-- None denotes the retained seam share. A link is tagged by some l.
def active (k : Nat) (s : Occupied) : Option Link → Prop
  | none => s 0 0 ∧ ¬s k k
  | some l => live k s l

theorem three_shares (k : Nat) (pos : 0 < k) (s : Occupied)
    (a : s 0 0) (b : ¬s k k) :
    ∃ l r, active k s none ∧ active k s (some l) ∧ active k s (some r) ∧
      some l ≠ some r ∧ some l ≠ none ∧ some r ≠ none := by
  obtain ⟨l,r,h,g,e⟩ := two_moving k pos s a b
  exact ⟨l,r,⟨a,b⟩,h,g,by simpa,by simp,by simp⟩

-- Orthogonal vacancies/signs on unseen shares. A mask can be any
-- physical subset. One escaped share rules out opposite-branch
-- coherence even between different shapes with different escaped sets.
noncomputable def exterior (k : Nat) (s : Occupied) (mask : Option Link → Prop)
    (q : Bool) (x : Option Link) : Option Bool := by
  classical
  exact if mask x ∧ active k s x then some q else none

theorem hidden_share (k : Nat) (s t : Occupied) (mask : Option Link → Prop)
    (q p : Bool) (e : exterior k s mask q = exterior k t mask p)
    (x : Option Link) (h : mask x) (a : active k s x) : q = p := by
  have z := congrFun e x
  simp only [exterior,ite_eq_left (And.intro h a)] at z
  split at z
  · exact Option.some.inj z
  · contradiction

theorem unseen_seam (k : Nat) (s t : Occupied) (mask : Option Link → Prop)
    (a : s 0 0) (b : ¬s k k) (h : mask none) (q : Bool) :
    exterior k s mask q ≠ exterior k t mask (!q) := by
  intro e
  have z := hidden_share k s t mask q (!q) e none h ⟨a,b⟩
  cases q <;> contradiction

/-! ## Counting the phase. Use a zero-based interior coordinate i,
representing physical position i+1. Exponents here are in units π/2. -/

def bulk (n : Nat) := (List.range (n-2)).flatMap fun i =>
  (List.range (n-2)).map fun j => (i+1,j+1)

theorem interior_test (n x : Nat) (h : 2 ≤ n) :
    (∃ i, i < n-2 ∧ x = i+1) ↔ 0 < x ∧ x+1 < n := by
  constructor
  · rintro ⟨i,g,e⟩
    omega
  · intro t
    exact ⟨x-1,by omega,by omega⟩

theorem bulk_length (n : Nat) : (bulk n).length = (n-2)*(n-2) := by
  suffices h : ∀ l : List Nat,
      (l.flatMap fun i => (List.range (n-2)).map fun j => (i+1,j+1)).length
       = l.length * (n-2) by
    simpa [bulk] using h (List.range (n-2))
  intro l
  induction l with
  | nil => simp
  | cons i l ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem square_mod (j : Nat) : j*j%4 = j%2 := by
  rw [Nat.mul_mod]
  have : j%4 = 0 ∨ j%4 = 1 ∨ j%4 = 2 ∨ j%4 = 3 := by omega
  rcases this with h|h|h|h <;> rw [h] <;> omega

theorem bulk_phase (n : Nat) (h : 2 ≤ n) : (bulk n).length % 4 = n%2 := by
  rw [bulk_length,square_mod]
  omega

-- False is q=+1 and true is q=−1. Their factors are i and −i.
def exponent (m : Nat) (q : Bool) := (if q then 3*m else m)%4

theorem aligned (n : Nat) (h : 2 ≤ n) (e : n%2=0) (q : Bool) :
    exponent (bulk n).length q = 0 := by
  have := bulk_phase n h
  cases q <;> simp [exponent] <;> omega

theorem opposed (n : Nat) (h : 2 ≤ n) (e : n%2=1) :
    exponent (bulk n).length false = 1 ∧ exponent (bulk n).length true = 3 := by
  have := bulk_phase n h
  simp [exponent]
  omega

/-! ## Reciprocal coupling. A quarter turn sends (a,b) to (−b,a) in
one handedness. Reversing this convention negates its overlap. -/
def energy (a b : Int) := a*a + b*b
def evenOverlap (a b : Int) := b*a + a*b
def oddOverlap (a b : Int) := b*(-b) + a*a

theorem twice_product (a b : Int) : evenOverlap a b = 2*(a*b) := by
  unfold evenOverlap
  rw [Int.mul_comm b a]
  omega

theorem odd_difference (a b : Int) : oddOverlap a b = a*a - b*b := by
  simp only [oddOverlap,Int.mul_neg]
  omega

theorem plus_gap (a b : Int) :
    energy a b - evenOverlap a b = (a-b)*(a-b) := by
  simp only [energy,evenOverlap,Int.sub_mul,Int.mul_sub]
  omega

theorem minus_gap (a b : Int) :
    energy a b + evenOverlap a b = (a+b)*(a+b) := by
  simp only [energy,evenOverlap,Int.add_mul,Int.mul_add]
  omega

theorem sq_nonneg (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have g : 0 ≤ -a := by omega
    simpa [Int.neg_mul,Int.mul_neg] using Int.mul_nonneg g g

theorem norm_bound (a b : Int) :
    -energy a b ≤ evenOverlap a b ∧ evenOverlap a b ≤ energy a b := by
  have h := plus_gap a b
  have g := minus_gap a b
  have := sq_nonneg (a+b)
  have := sq_nonneg (a-b)
  omega

theorem equality (a b : Int) :
    (evenOverlap a b).natAbs = (energy a b).natAbs ↔ a=b ∨ a= -b := by
  rw [Int.natAbs_eq_natAbs_iff]
  have h := plus_gap a b
  have g := minus_gap a b
  constructor
  · intro z
    rcases z with z|z
    · have e : (a-b)*(a-b) = 0 := by omega
      have := Int.mul_eq_zero.mp e
      omega
    · have e : (a+b)*(a+b) = 0 := by omega
      have := Int.mul_eq_zero.mp e
      omega
  · intro z
    rcases z with z|z
    · have e : a-b = 0 := by omega
      rw [e] at h
      omega
    · have e : a+b = 0 := by omega
      rw [e] at g
      omega

theorem odd_dark (a b : Int) :
    oddOverlap a b = 0 ↔ a=b ∨ a= -b := by
  rw [odd_difference]
  have h : (a-b)*(a+b) = a*a-b*b := by
    simp only [Int.sub_mul,Int.mul_add,Int.mul_comm b a]
    omega
  rw [←h,Int.mul_eq_zero]
  omega

/-! ## Real records. Check the trace inequality after multiplying
all weights by a common denominator. A record consists of a success
weight, its complementary diagonal entry and the full effect trace.
Nonnegativity of the omitted diagonal entries is the only hypothesis. -/
structure Record where
  good : Int
  other : Int
  tr : Int
  valid : good + other ≤ tr

def contrast (r : Record) := r.good - r.other

theorem single (r : Record) : 2*r.good - r.tr ≤ contrast r := by
  unfold contrast
  have := r.valid
  omega

theorem many (rs : List Record) :
    2*(rs.map Record.good).sum - (rs.map Record.tr).sum ≤
    (rs.map contrast).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have := single r
    simp only [List.map_cons,List.sum_cons]
    omega

theorem full_rate (rs : List Record)
    (hidden : (rs.map contrast).sum ≤ 0) :
    2*(rs.map Record.good).sum ≤ (rs.map Record.tr).sum := by
  have := many rs
  omega

end LastRepair
