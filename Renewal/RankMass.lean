module

public import BlockReader

@[expose] public section

/-!
# How little mass can the bottom ranks carry?

Index ranks from zero. Suppose the next weight is at most a/b times
the present one, where a ≥ b > 0. Among positive distributions, a
geometric progression attains the smallest possible cumulative mass
at every rank simultaneously. For a = b the bound becomes k/n.

The inequalities use integer weights without dividing by the total.
For a probability interpretation require nonnegative masses with
positive sum. Ranking in increasing order gives the bottom-k reading.
The proof itself needs only adjacent inequalities. It does not assume
a mechanism producing the ranks, stationarity, or detailed balance.
-/
namespace RankMass
open Seed BlockReader
variable {a b : Int} {n k : Nat} {f : Nat → Int}

def Adjacent (a b : Int) (n : Nat) (f : Nat → Int) :=
  ∀ i, i+1 < n → b*f (i+1) ≤ a*f i

theorem geometric_step (a b : Int) (n : Nat) :
    Adjacent a b n (term a b n) := by
  intro i hi
  rw [term_link a b n i hi]
  exact Int.le_refl _

theorem cross (scale : b ≤ a) (pos : 0 < b) (step : Adjacent a b n f)
    (i j : Nat) (order : i ≤ j) (limit : j < n) :
    f j * term a b n i ≤ term a b n j * f i := by
  induction j with
  | zero =>
    have h : i = 0 := by omega
    rw [h,Int.mul_comm]
    exact Int.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e,Int.mul_comm]
      exact Int.le_refl _
    have prev := ih (by omega) (by omega)
    have g : 0 < term a b n i := Int.mul_pos (Int.pow_pos (by omega)) (Int.pow_pos pos)
    have one := Int.mul_le_mul_of_nonneg_right (step j limit) (Int.le_of_lt g)
    rw [Int.mul_assoc,Int.mul_assoc] at one
    have two := Int.mul_le_mul_of_nonneg_left prev (show 0 ≤ a by omega)
    rw [← Int.mul_assoc a (term a b n j),term_link a b n j limit,Int.mul_assoc b] at two
    exact Int.le_of_mul_le_mul_left (Int.le_trans one two) pos

/-- Sum the cross inequalities over i < k and k ≤ j < n. The
inner square of the two cumulative totals cancels exactly. -/
theorem rectangle (f g : Nat → Int) (bound : k ≤ n)
    (ordered : ∀ i, i < k → ∀ j, k ≤ j → j < n → f j*g i ≤ g j*f i) :
    total f n * total g k ≤ total g n * total f k := by
  induction n with
  | zero =>
    have z : k = 0 := by omega
    rw [z,total,total]
    exact Int.le_refl _
  | succ n ih =>
    by_cases e : k = n+1
    · rw [e,Int.mul_comm]
      exact Int.le_refl _
    have h : k ≤ n := by omega
    have prev := ih h (fun i hi j lo up => ordered i hi j lo (by omega))
    have column : f n * total g k ≤ g n * total f k := by
      rw [← total_mul,← total_mul]
      exact total_le (fun i hi => ordered i hi n h (by omega))
    rw [total,total,Int.add_mul,Int.add_mul]
    exact Int.add_le_add prev column

theorem bottom_sum (scale : b ≤ a) (pos : 0 < b) (step : Adjacent a b n f)
    (bound : k ≤ n) :
    total f n * total (term a b n) k ≤ total (term a b n) n * total f k := by
  apply rectangle _ _ bound
  intro i hi j lo up
  exact cross scale pos step i j (by omega) up

/-- For a > b and positive total this is
    P(bottom k) ≥ ((a/b)^k - 1) / ((a/b)^n - 1). -/
theorem rational_floor (scale : b ≤ a) (pos : 0 < b) (step : Adjacent a b n f)
    (bound : k ≤ n) :
    (a^k*b^(n-k)-b^n)*total f n ≤ (a^n-b^n)*total f k := by
  have h := Int.mul_le_mul_of_nonneg_left (bottom_sum scale pos step bound)
    (show 0 ≤ a-b by omega)
  rw [Int.mul_comm (total f n),← Int.mul_assoc,partial_series a b n k bound,
    ← Int.mul_assoc (a-b),geometric] at h
  exact h

theorem one_power (n : Nat) : (1 : Int)^n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,ih,Int.mul_one]

theorem integer_floor (scale : 1 ≤ a)
    (step : ∀ i, i+1 < n → f (i+1) ≤ a*f i) (bound : k ≤ n) :
    (a^k-1)*total f n ≤ (a^n-1)*total f k := by
  have h : Adjacent a 1 n f := by
    intro i hi
    rw [Int.one_mul]
    exact step i hi
  simpa only [one_power,Int.mul_one] using rational_floor scale (by decide) h bound

theorem uniform_floor (pos : 0 < b) (step : Adjacent b b n f)
    (bound : k ≤ n) :
    (k : Int)*total f n ≤ (n : Int)*total f k := by
  have h : Adjacent 1 1 n f := by
    intro i hi
    rw [Int.one_mul,Int.one_mul]
    exact Int.le_of_mul_le_mul_left (step i hi) pos
  have u := bottom_sum (Int.le_refl _) (by decide) h bound
  have eq : term 1 1 n = fun _ => 1 := by funext i; simp [term,one_power]
  rw [eq,total_const,total_const,Int.mul_one,Int.mul_one,Int.mul_comm (total f n)] at u
  exact u

theorem simultaneous_equality (a b : Int) (n k : Nat) (bound : k ≤ n) :
    (a^k*b^(n-k)-b^n)*total (term a b n) n =
      (a^n-b^n)*total (term a b n) k := by
  rw [← partial_series a b n k bound,← show gap a b n = a^n-b^n by rfl,← geometric]
  ac_rfl

end RankMass
