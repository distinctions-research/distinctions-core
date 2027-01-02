module

public import Std

@[expose] public section

/-!
# PacketBalance
All work and stock counts are natural numbers in the same accounting unit.
An enabled conversion is a physical assumption, not an energy equation.
Every repetition has the specified input and output totals. Unused stock
may be discarded. No unmeasured replenishment enters a run. Forward and
reverse runs may start from different bounded stores.
-/

namespace PacketBalance

/-- A run of N identical conversions with a reserve in [0,B]. -/
def Run (N B input output : Nat) : Prop :=
  ∃ stock : Nat → Nat, (∀ t, stock t ≤ B) ∧
    ∀ t < N, stock (t+1) + output ≤ stock t + input

def Both (N B x y : Nat) : Prop := Run N B x y ∧ Run N B y x

def Gap (B x y : Nat) : Prop := x ≤ y + B ∧ y ≤ x + B

theorem budget (N B x y : Nat) : Run N B x y ↔ N*y ≤ N*x + B := by
  constructor
  · rintro ⟨s,bound,step⟩
    have accum : ∀ t ≤ N, s t + t*y ≤ s 0 + t*x := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have prev := ih (by omega)
        have next := step t (by omega)
        rw [Nat.succ_mul,Nat.succ_mul]
        omega
    have total := accum N (by omega)
    have start := bound 0
    omega
  · intro h
    refine ⟨fun t => (N-t)*(y-x), ?_, ?_⟩
    · intro t
      have w := Nat.mul_le_mul_right (y-x) (Nat.sub_le N t)
      rw [Nat.mul_sub N y x] at w
      dsimp only
      omega
    · intro t ht
      have eq : N-t = N-(t+1)+1 := by omega
      dsimp only
      rw [eq,Nat.succ_mul]
      omega

theorem both_iff (N B x y : Nat) :
    Both N B x y ↔ Gap B (N*x) (N*y) := by
  unfold Both Gap
  rw [budget,budget]
  omega

theorem rigid (N B x y : Nat) (h : B < N) (r : Both N B x y) : x = y := by
  obtain ⟨l,u⟩ := (both_iff N B x y).mp r
  by_cases hl : x < y
  · have := Nat.mul_le_mul_left N hl
    rw [Nat.mul_succ] at this
    omega
  by_cases hu : y < x
  · have := Nat.mul_le_mul_left N hu
    rw [Nat.mul_succ] at this
    omega
  omega

/-- The threshold is sharp. At N = B, adjacent costs can still differ. -/
theorem boundary (B x : Nat) : Both B B x (x+1) := by
  rw [both_iff,Nat.mul_succ]
  unfold Gap
  omega

/-- Repeated splitting and merging by one unit at energies 2 through top. -/
def Splits (f : Nat → Nat) (top N B : Nat) : Prop :=
  ∀ j, 1 ≤ j → j < top → Both N B (f (j+1)) (f j + f 1)

/-- The uncertainty grows by at most B for each independent split test.
No division or rounding is implicit. Only positive energy labels matter. -/
theorem estimate (f : Nat → Nat) (top N B : Nat) (r : Splits f top N B)
    (j : Nat) (hj : j+1 ≤ top) :
    Gap (j*B) (N*f (j+1)) ((j+1)*(N*f 1)) := by
  induction j with
  | zero => simp [Gap]
  | succ j ih =>
    have prev := ih (by omega)
    have h := (both_iff _ _ _ _).mp (r (j+1) (by omega) hj)
    rw [Nat.mul_add] at h
    unfold Gap at *
    rw [Nat.succ_mul (j+1),Nat.succ_mul j B]
    omega

/-- The bound is attained simultaneously at every energy when B=N.
Even completely flat tolls satisfy the split tests at that budget. -/
theorem flat_iff (N B k : Nat) :
    Both N B k (k+k) ↔ N*k ≤ B := by
  rw [both_iff,Nat.mul_add]
  unfold Gap
  omega

theorem proportional (f : Nat → Nat) (top N B : Nat) (r : Splits f top N B)
    (large : B < N) (j : Nat) (lo : 1 ≤ j) (hi : j ≤ top) :
    f j = j*f 1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases z : j = 0
    · simp [z]
    have prev := ih (by omega) (by omega)
    have e := rigid _ _ _ _ large (r j (by omega) hi)
    rw [e,prev,Nat.succ_mul]

/-- Conversion of each species into a calibrated packet of the same energy.
Each calibration may use its own store, replenished only between runs. -/
theorem conversion {S : Type} (f : Nat → Nat) (top N B : Nat)
    (r : Splits f top N B) (large : B < N)
    (energy weight : S → Nat)
    (mix : ∀ s, Both N B (weight s) (f (energy s)))
    (s : S) (lo : 1 ≤ energy s) (hi : energy s ≤ top) :
    weight s = energy s * f 1 := by
  rw [rigid _ _ _ _ large (mix s), proportional f top N B r large _ lo hi]

/-- An invisible positive-energy packet cannot be in that same connected
conversion family if one unit has positive weight. -/
theorem inert (f : Nat → Nat) (top N B : Nat) (r : Splits f top N B)
    (large : B < N) (j : Nat) (lo : 1 ≤ j) (hi : j ≤ top)
    (h : Both N B 0 (f j)) : f 1 = 0 := by
  have e := rigid _ _ _ _ large h
  rw [proportional f top N B r large _ lo hi] at e
  by_cases z : f 1 = 0
  · exact z
  · have := Nat.mul_pos lo (Nat.pos_of_ne_zero z)
    omega

/-- Unlimited alternation is weaker than two separately repeatable runs.
A split consuming k more units than arrive and its reverse can be alternated
forever on one reserve of size k, despite a positive flat per-packet toll. -/
theorem alternating (k : Nat) :
    ∃ stock : Nat → Nat, (∀ t, stock t ≤ k) ∧
      ∀ t, stock (t+1) + (if t % 2 = 0 then k+k else k) =
        stock t + (if t % 2 = 0 then k else k+k) := by
  refine ⟨fun t => if t % 2 = 0 then k else 0, ?_, ?_⟩
  · intro t
    dsimp only
    split <;> omega
  · intro t
    dsimp only
    split <;> split <;> omega

/-- Equal-energy exchanges that conserve the number of packets.
The two incoming labels are (j+1,1) and the two outgoing labels are (j,2). -/
def Exchanges (f : Nat → Nat) (top N B : Nat) : Prop :=
  ∀ j, 1 ≤ j → j < top → Both N B (f (j+1) + f 1) (f j + f 2)

/-- Number-preserving unit transfers alone imply an affine function of energy.
The rearrangement avoids assuming that the fitted slope is positive. -/
theorem affine (f : Nat → Nat) (top N B : Nat) (r : Exchanges f top N B)
    (large : B < N) (j : Nat) (hi : j+1 ≤ top) :
    f (j+1) + j*f 1 = f 1 + j*f 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := rigid _ _ _ _ large (r (j+1) (by omega) hi)
    have prev := ih (by omega)
    rw [Nat.succ_mul,Nat.succ_mul]
    omega

/-- Any one reversible merge at positive input energies fixes the intercept.
This avoids requiring all the number-changing channels in Splits. -/
theorem oneMerge (f : Nat → Nat) (top N B : Nat) (r : Exchanges f top N B)
    (large : B < N) (x y : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) (hi : x+y ≤ top)
    (merge : Both N B (f x + f y) (f (x+y))) :
    f 2 = f 1 + f 1 := by
  cases x with
  | zero => omega
  | succ u =>
    cases y with
    | zero => omega
    | succ v =>
      have add := rigid _ _ _ _ large merge
      change f (u+1) + f (v+1) = f (u.succ + v.succ) at add
      have ex := affine f top N B r large u (by omega)
      have ey := affine f top N B r large v (by omega)
      have ez := affine f top N B r large (u+v+1) (by omega)
      have same : u+v+1+1 = u.succ+v.succ := by omega
      rw [same,Nat.succ_mul,Nat.succ_mul,Nat.add_mul,Nat.add_mul] at ez
      omega

theorem exchangeLaw (f : Nat → Nat) (top N B : Nat) (r : Exchanges f top N B)
    (large : B < N) (x y : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) (hi : x+y ≤ top)
    (merge : Both N B (f x + f y) (f (x+y))) (j : Nat) (hj : j+1 ≤ top) :
    f (j+1) = (j+1)*f 1 := by
  have ef := affine f top N B r large j hj
  rw [oneMerge f top N B r large x y hx hy hi merge, Nat.mul_add] at ef
  rw [Nat.succ_mul]
  omega

/-- Zero cost on all packets passes all the tests. -/
theorem zero (top N B : Nat) : Splits (fun _ => 0) top N B := by
  intro j _ _
  rw [both_iff]
  simp [Gap]

/-- A fixed positive toll passes every two-to-two experiment, even with
no reserve. Number-changing access is essential for the above inference. -/
theorem countOnly (N k : Nat) : Both N 0 (k+k) (k+k) := by
  rw [both_iff]
  simp [Gap]

#print axioms budget
#print axioms rigid
#print axioms estimate
#print axioms proportional
#print axioms conversion
#print axioms inert
#print axioms flat_iff
#print axioms zero
#print axioms boundary
#print axioms affine
#print axioms exchangeLaw
#print axioms countOnly
#print axioms alternating

end PacketBalance
