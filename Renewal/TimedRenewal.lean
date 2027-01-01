module

public import Std

@[expose] public section

/- Consequences of the exposure inequalities on any common integer
   scale. The analytic and operator inequalities are hypotheses here.
   This also covers rational inputs after clearing denominators. -/
namespace ArmRenewal

def total (v : Nat → Int) : Nat → Int
 | 0 => 0
 | n+1 => total v n + v n

theorem balance (n : Nat) (entropy cost info : Nat → Int)
    (step : ∀ j, j<n → cost j - info j ≤ entropy (j+1) - entropy j) :
    total cost n - total info n ≤ entropy n - entropy 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have m := ih (fun j hj => step j (by omega))
    have s := step n (by omega)
    rw [total,total]
    omega

theorem floor_total (n : Nat) (x : Nat → Int) (c : Int)
    (bound : ∀ j, j<n → c ≤ x j) :
    (n:Int)*c ≤ total x n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h := ih (fun j hj => bound j (by omega))
    have s := bound n (by omega)
    rw [total,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem heat (n : Nat) (S cost info : Nat → Int) (c reserve gain Q : Int)
    (hit : ∀ j, j<n → cost j - info j ≤ S (j+1) - S j)
    (working : ∀ j, j<n → c ≤ cost j)
    (memory : S n - S 0 ≤ gain + reserve)
    (gibbs : gain ≤ Q) :
    (n:Int)*c - total info n - reserve ≤ Q := by
  have := balance n S cost info hit
  have := floor_total n cost c working
  omega

theorem finite_supply (n : Nat) (S cost info : Nat → Int) (c room credit : Int)
    (hit : ∀ j, j<n → cost j - info j ≤ S (j+1) - S j)
    (working : ∀ j, j<n → c ≤ cost j)
    (finite : S n - S 0 ≤ room) (budget : total info n ≤ credit) :
    (n:Int)*c ≤ room+credit := by
  have := balance n S cost info hit
  have := floor_total n cost c working
  omega

theorem source_credit (n : Nat) (info prefixH : Nat → Int) (bit : Int)
    (step : ∀ j, j<n → info j ≤ bit - (prefixH (j+1) - prefixH j)) :
    total info n ≤ (n:Int)*bit - (prefixH n - prefixH 0) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h := ih (fun j hj => step j (by omega))
    have s := step n (by omega)
    rw [total,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

-- With seven widths bounded by W, a strict circle cover forces
-- the individual lower bound and a strict total slack budget.
def allSeven (w : Fin 7 → Int) :=
  w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6

theorem essential (W half : Int) (w : Fin 7 → Int)
    (bound : ∀ i, w i ≤ W) (cover : half < allSeven w)
    (i : Fin 7) : half - 6*W < w i := by
  unfold allSeven at cover
  have := bound 0
  have := bound 1
  have := bound 2
  have := bound 3
  have := bound 4
  have := bound 5
  have := bound 6
  have fin : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by
    exact (show ∀ j : Fin 7, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 by decide) i
  rcases fin with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem slack (W half : Int) (w : Fin 7 → Int) (cover : half < allSeven w) :
    allSeven (fun i => W - w i) < 7*W-half := by
  simp only [allSeven] at *
  omega

-- A shifted circular offset difference d at lag k lies between
-- -(7-k)h and kh. Its variance has a linear pointwise envelope.
theorem square_line (d a b : Int) (low : -a ≤ d) (high : d ≤ b) :
    d*d ≤ a*b + (b-a)*d := by
  have h := Int.mul_nonneg (show 0 ≤ a+d by omega) (show 0 ≤ b-d by omega)
  rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm d b] at h
  rw [Int.sub_mul]
  omega

theorem lag_bound (a b : Int) (d : Fin 7 → Int)
    (low : ∀ i, -a ≤ d i) (high : ∀ i, d i ≤ b)
    (periodic : allSeven d = 0) :
    allSeven (fun i => d i * d i) ≤ 7*(a*b) := by
  have atIndex (i : Fin 7) := square_line (d i) a b (low i) (high i)
  have := atIndex 0
  have := atIndex 1
  have := atIndex 2
  have := atIndex 3
  have := atIndex 4
  have := atIndex 5
  have := atIndex 6
  have hs := congrArg (fun x => (b-a) * x) periodic
  simp only [allSeven] at *
  simp only [Int.mul_add, Int.mul_zero] at hs
  omega

theorem three_lags (d1 d2 d3 variance hsq : Int)
    (first : d1 ≤ 7*6*hsq) (second : d2 ≤ 7*10*hsq)
    (third : d3 ≤ 7*12*hsq)
    (centered : d1+d2+d3=7*variance) : variance ≤ 28*hsq := by omega

/-! ## Seven phases, from the gap condition to the variance

The offsets are centered at zero in a common integer unit. Ordering
the centers around the circle gives an upper bound on each forward
increment, including the wraparound. This is the only geometric input.
The next lemmas derive the reverse bounds and count every unordered
pair once. Thus the previous lag assumptions need no separate check.
-/

def advance (k : Nat) (i : Fin 7) : Fin 7 := ⟨(i.val+k)%7, by omega⟩

def lag (x : Fin 7 → Int) (k : Nat) (i : Fin 7) :=
  x (advance k i) - x i

def square (z : Int) := z*z
def energy (x : Fin 7 → Int) := allSeven (fun i => square (x i))

theorem add_step (k l : Nat) (i : Fin 7) :
    advance k (advance l i) = advance (l+k) i := by
  apply Fin.ext
  simp only [advance]
  omega

theorem shifted_sum (x : Fin 7 → Int) (k : Nat) :
    allSeven (fun i => x (advance k i)) = allSeven x := by
  have turn (z : Fin 7 → Int) : allSeven (fun i => z (advance 1 i)) = allSeven z := by
    change z 1+z 2+z 3+z 4+z 5+z 6+z 0 = z 0+z 1+z 2+z 3+z 4+z 5+z 6
    omega
  induction k with
  | zero => rfl
  | succ k ih =>
    have p := turn (fun i => x (advance k i))
    simp only [add_step,Nat.add_comm 1 k] at p
    exact p.trans ih

theorem lag_cancels (x : Fin 7 → Int) (k : Nat) :
    allSeven (lag x k) = 0 := by
  have h := shifted_sum x k
  simp only [lag,allSeven] at *
  omega

theorem upper_increment (x : Fin 7 → Int) (h : Int) (bound : ∀ i, lag x 1 i ≤ h)
    (k : Nat) (i : Fin 7) : lag x k i ≤ k*h := by
  induction k with
  | zero =>
    have id : advance 0 i = i := by apply Fin.ext; simp only [advance]; omega
    simp [lag,id]
  | succ k ih =>
    have b := bound (advance k i)
    simp only [lag,add_step,Int.natCast_succ,Int.add_mul,Int.one_mul] at b ih ⊢
    omega

theorem lower_increment (x : Fin 7 → Int) (h : Int) (bound : ∀ i, lag x 1 i ≤ h)
    (k : Nat) (small : k ≤ 7) (i : Fin 7) : -(((7-k : Nat) : Int)*h) ≤ lag x k i := by
  have b := upper_increment x h bound (7-k) (advance k i)
  have id : advance 7 i = i := by apply Fin.ext; simp only [advance]; omega
  rw [lag,add_step,Nat.add_sub_of_le small,id] at b
  unfold lag
  omega

theorem lag_energy (x : Fin 7 → Int) (h : Int) (bound : ∀ i, lag x 1 i ≤ h)
    (k : Nat) (small : k ≤ 7) :
    energy (lag x k) ≤ 7*((((7-k : Nat) : Int)*h)*(k*h)) :=
  lag_bound _ _ _ (lower_increment x h bound k small) (upper_increment x h bound k)
    (lag_cancels x k)

/-- Discrete variance identity before imposing a choice of origin. -/
theorem pair_identity (x : Fin 7 → Int) :
    energy (lag x 1) + energy (lag x 2) + energy (lag x 3) =
      7*energy x - square (allSeven x) := by
  change (square (x 1 - x 0) +
       square (x 2 - x 1) +
       square (x 3 - x 2) +
       square (x 4 - x 3) +
       square (x 5 - x 4) +
       square (x 6 - x 5) +
       square (x 0 - x 6)) +
    (square (x 2 - x 0) +
       square (x 3 - x 1) +
       square (x 4 - x 2) +
       square (x 5 - x 3) +
       square (x 6 - x 4) +
       square (x 0 - x 5) +
       square (x 1 - x 6)) +
    (square (x 3 - x 0) +
       square (x 4 - x 1) +
       square (x 5 - x 2) +
       square (x 6 - x 3) +
       square (x 0 - x 4) +
       square (x 1 - x 5) +
       square (x 2 - x 6)) =
    7*energy x - square (allSeven x)
  simp only [square,energy,allSeven,Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_comm]
  omega

theorem centered_bound (x : Fin 7 → Int) (h : Int) (bound : ∀ i, lag x 1 i ≤ h)
    (center : allSeven x = 0) : energy x ≤ 28*(h*h) := by
  have aux (a b : Int) : 7*(a*h*(b*h)) = 7*(a*b)*(h*h) := by ac_rfl
  have one := lag_energy x h bound 1 (by decide)
  have two := lag_energy x h bound 2 (by decide)
  have three := lag_energy x h bound 3 (by decide)
  rw [aux] at one two three
  have eq := pair_identity x
  rw [center,show square 0 = 0 by decide,Int.sub_zero] at eq
  exact three_lags _ _ _ _ _ one two three eq

/-- A single gap absorbs the entire slack. -/
theorem centered_sharp :
    let x := fun i : Fin 7 => (i.val : Int) - 3
    allSeven x = 0 ∧ (∀ i, lag x 1 i ≤ 1) ∧ energy x = 28 := by decide

end ArmRenewal
