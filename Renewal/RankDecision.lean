module

public import RankMass
public import ThroughReader

@[expose] public section

/-!
# An equal-prior decision from two ranked resident laws

Sort the resident states by increasing mass separately under the two
hypotheses. The classification errors form two subsets of ranks whose
sizes add to n. The orderings can be unrelated. If successive masses
increase by at most r > 1, the smallest possible equal-prior error is

    (r^floor(n/2) + r^ceil(n/2) - 2) / (2*(r^n-1)).

The two denominators of the actual probability laws may differ. All
quantities below are integer numerators after clearing denominators.
This concerns a single resident observation. Applying it to a dynamical
reader requires verifying the rank hypotheses for the observed laws.
-/

namespace RankDecision
open Seed

variable {r : Int} {n k i j : Nat}

/-- Sum of the two bottom-rank numerators before averaging. -/
def pairCost (r : Int) (i j : Nat) := (r^i-1) + (r^j-1)
def best (r : Int) (n : Nat) := pairCost r (n/2) ((n+1)/2)

theorem growth_step (hr : 1 < r) (i : Nat) : r^i < r^(i+1) := by
  have pos : 0 < r^i := Int.pow_pos (by omega)
  have h := Int.mul_lt_mul_of_pos_left hr pos
  rwa [Int.mul_one,← Int.pow_succ] at h

theorem strict_power (hr : 1 < r) (le : i < j) : r^i < r^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · subst j; exact growth_step hr _
    exact Int.lt_trans (ih (by omega)) (growth_step hr _)

theorem inward (hr : 1 < r) (le : i < j) :
    pairCost r (i+1) j < pairCost r i (j+1) := by
  have gain := Int.mul_pos (show 0 < r^j-r^i by have := strict_power hr le; omega)
    (show 0 < r-1 by omega)
  rw [Int.mul_sub,Int.sub_mul,Int.mul_one] at gain
  unfold pairCost
  rw [Int.pow_succ,Int.pow_succ]
  omega

/-- An imbalance of at least two admits a strict improvement. -/
theorem ordered_split (hr : 1 < r) (le : i ≤ j) :
    best r (i+j) ≤ pairCost r i j ∧
      (best r (i+j) = pairCost r i j ↔ j ≤ i+1) := by
  induction j generalizing i with
  | zero =>
    have e : i = 0 := by omega
    subst i
    exact ⟨Int.le_refl _,iff_of_true rfl (by decide)⟩
  | succ j ih =>
    by_cases h : j ≤ i
    · have eq : best r (i+(j+1)) = pairCost r i (j+1) := by
        rw [best,show (i+(j+1))/2=i by omega,show (i+(j+1)+1)/2=j+1 by omega]
      omega
    have step := inward hr (by omega : i < j)
    have u := (ih (i := i+1) (by omega)).1
    rw [show i+1+j=i+(j+1) by omega] at u
    omega

theorem sharp_split (hr : 1 < r) (size : i+j=n) :
    best r n ≤ pairCost r i j ∧
    (best r n = pairCost r i j ↔ i = n/2 ∨ i = (n+1)/2) := by
  subst n
  by_cases h : i ≤ j
  · have q := ordered_split hr h
    omega
  have q := ordered_split hr (by omega : j ≤ i)
  have eq : pairCost r j i = pairCost r i j := Int.add_comm _ _
  rw [eq,Nat.add_comm j i] at q
  omega

/-- With error masses e,f and total masses A,B, the actual mean
error is (e*B + f*A)/(2*A*B). The hypotheses give the two rank
floors. One common normalization is unnecessary. -/
theorem aggregate (hr : 1 < r) (size : i+j=n)
    {A B e f : Int} (pa : 0 < A) (pb : 0 < B)
    (first : (r^i-1)*A ≤ (r^n-1)*e) (second : (r^j-1)*B ≤ (r^n-1)*f) :
    best r n * (A*B) ≤ (r^n-1) * (e*B + f*A) := by
  have u := Int.mul_le_mul_of_nonneg_right first (Int.le_of_lt pb)
  have v := Int.mul_le_mul_of_nonneg_right second (Int.le_of_lt pa)
  have w := Int.mul_le_mul_of_nonneg_right (sharp_split hr size).1
    (Int.le_of_lt (Int.mul_pos pa pb))
  rw [pairCost,Int.add_mul] at w
  rw [Int.mul_assoc,Int.mul_assoc] at u v
  rw [Int.mul_comm B A] at v
  rw [Int.mul_add]
  omega

def card (d : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => card d m + (d m).toNat

def errors (w : Nat → Int) (d : Nat → Bool) (n : Nat) :=
  total (fun i => if d i then w i else 0) n

/-- The error set can be scattered among ranks. Taking the same
number of ranks from the bottom can only improve its mass. -/
theorem choose_bottom (w : Nat → Int) (d : Nat → Bool)
    (sorted : ∀ i j, i ≤ j → j < n → w i ≤ w j) :
    card d n ≤ n ∧ total w (card d n) ≤ errors w d n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,Int.le_refl _⟩
  | succ n ih =>
    obtain ⟨le,b⟩ := ih (fun i j u v => sorted i j u (by omega))
    have last := sorted (card d n) n le (by omega)
    unfold errors at *
    rw [card,total]
    cases e : d n <;> simp [e,total] <;> omega

/-- Each list is sorted in its own order. The same decision has
complementary error sets in the common underlying state space. -/
structure Ranked (r : Int) (n : Nat) (w : Nat → Int) : Prop where
  mass : 0 < total w n
  sorted : ∀ i j, i ≤ j → j < n → w i ≤ w j
  step : ∀ i, i+1 < n → w (i+1) ≤ r*w i

theorem rank_error (hr : 1 < r) {w : Nat → Int} (law : Ranked r n w)
    (d : Nat → Bool) :
    (r^(card d n)-1)*total w n ≤ (r^n-1)*errors w d n := by
  obtain ⟨le,b⟩ := choose_bottom w d law.sorted
  have h := RankMass.integer_floor (by omega : 1 ≤ r) law.step le
  have pos : 0 < r^n := Int.pow_pos (by omega)
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_left b (by omega))

theorem decision_bound (hr : 1 < r) {w v : Nat → Int}
    (a : Ranked r n w) (b : Ranked r n v) (d h : Nat → Bool)
    (same_test : card d n + card h n = n) :
    best r n * (total w n * total v n) ≤
      (r^n-1)*(errors w d n*total v n + errors v h n*total w n) :=
  aggregate hr same_test a.mass b.mass (rank_error hr a d) (rank_error hr b h)

/-- Exact comparison to the target for each smaller state space. -/
theorem seven_comparison (lo : 1 ≤ n) (hi : n ≤ 7) :
    2*154472*((9:Int)^n-1) < 10^9 * best 9 n := by
  have options : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem seven_floor (lo : 1 ≤ n) (hi : n ≤ 7) {A B x : Int}
    (pa : 0 < A) (pb : 0 < B)
    (low : best 9 n * (A*B) ≤ ((9:Int)^n-1)*x) :
    154472 * (2*(A*B)) < 10^9*x := by
  have u := Int.mul_lt_mul_of_pos_right (seven_comparison lo hi) (Int.mul_pos pa pb)
  have v := Int.mul_le_mul_of_nonneg_left low (by decide : (0:Int) ≤ 10^9)
  have w : 0 < (9:Int)^n := Int.pow_pos (by decide)
  apply Int.lt_of_mul_lt_mul_left (a := (9:Int)^n-1) _ (by omega)
  calc
    _ = 2*154472*((9:Int)^n-1)*(A*B) := by ac_rfl
    _ < 10^9 * best 9 n * (A*B) := u
    _ = 10^9 * (best 9 n * (A*B)) := Int.mul_assoc _ _ _
    _ ≤ 10^9 * (((9:Int)^n-1)*x) := v
    _ = _ := by ac_rfl

/-- No binary decision on one through seven such resident states
reaches an equal-prior mean error of 154472 / 10^9. -/
theorem seven_impossible (lo : 1 ≤ n) (hi : n ≤ 7)
    {w v : Nat → Int} (a : Ranked 9 n w) (b : Ranked 9 n v)
    (d h : Nat → Bool) (same_test : card d n + card h n = n) :
    154472 * (2*(total w n * total v n)) <
      10^9*(errors w d n*total v n + errors v h n*total w n) :=
  seven_floor lo hi a.mass b.mass (decision_bound (by decide) a b d h same_test)

def initial (k i : Nat) := decide (i < k)

theorem initial_mass (w : Nat → Int) (k n : Nat) :
    card (initial k) n = min n k ∧ errors w (initial k) n = total w (min n k) := by
  induction n with
  | zero => simp [card,errors,total]
  | succ n ih =>
    unfold errors at ih ⊢
    rw [card,total,ih.1,ih.2]
    by_cases e : n < k
    · rw [Nat.min_eq_left (by omega : n+1 ≤ k),Nat.min_eq_left (Nat.le_of_lt e)]
      simp [initial,e,total]
    · rw [Nat.min_eq_right (by omega : k ≤ n+1),Nat.min_eq_right (by omega : k ≤ n)]
      simp [initial,e]

theorem opposite_order (limit : i < n) (bound : k ≤ n) :
    initial k i = !(initial (n-k) (n-1-i)) := by
  by_cases e : i < k
  · simp [initial,e,show ¬ n-1-i<n-k by omega]
  · simp [initial,e,show n-1-i<n-k by omega]

def ladder (r : Int) (i : Nat) := r^i

theorem ladder_ranked (hr : 1 < r) (lo : 0 < n) : Ranked r n (ladder r) := by
  constructor
  · induction n with
    | zero => omega
    | succ n ih =>
      rw [total]
      have p : 0 < ladder r n := Int.pow_pos (by omega)
      cases n with
      | zero => simpa [total] using p
      | succ n => exact Int.add_pos (ih (by omega)) p
  · intro i j le _
    by_cases eq : i = j
    · rw [eq]; exact Int.le_refl _
    exact Int.le_of_lt (strict_power hr (by omega : i < j))
  · intro i _
    rw [ladder,ladder,Int.pow_succ,Int.mul_comm]
    exact Int.le_refl _

theorem ladder_attains (r : Int) (bound : k ≤ n) :
    (r^k-1)*total (ladder r) n =
      (r^n-1)*errors (ladder r) (initial k) n := by
  have u := RankMass.simultaneous_equality r 1 n k bound
  have e : BlockReader.term r 1 n = ladder r := by
    funext i
    simp [BlockReader.term,ladder,RankMass.one_power]
  rw [(initial_mass _ _ _).2,Nat.min_eq_right bound]
  simpa only [e,RankMass.one_power,Int.mul_one] using u

/-- Opposite rankings with identical increasing geometric weights
simultaneously realize both lower bounds with one decision rule. -/
theorem decision_attained (r : Int) (n : Nat) :
    let a := initial (n/2)
    let b := initial ((n+1)/2)
    let w := ladder r
    (∀ i, i < n → a i = !(b (n-1-i))) ∧ card a n + card b n = n ∧
    best r n * total w n = (r^n-1)*(errors w a n + errors w b n) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [← show n-n/2=(n+1)/2 by omega]
    exact opposite_order hi (by omega)
  · rw [(initial_mass (ladder r) _ _).1,(initial_mass (ladder r) _ _).1]
    omega
  · rw [best,pairCost,Int.add_mul,ladder_attains _ (by omega : n/2 ≤ n),
      ladder_attains _ (by omega : (n+1)/2 ≤ n),Int.mul_add]

/-- The actual eight-state transparent gate reaches the optimal
split. Both conditional errors are 1/6562, strictly below target. -/
theorem eight_suffices :
    best 9 8 * 6562 = 2*((9:Int)^8-1) ∧
    ThroughReader.span 9 1 7 0 8 = 6562*ThroughReader.span 9 1 7 0 4 ∧
    ThroughReader.span 1 9 7 0 8 = 6562*ThroughReader.span 1 9 7 4 4 ∧
    10^9 < 154472*6562 := ⟨by decide,ThroughReader.eight⟩

variable {V : Type}

theorem card_on_ranking (states : Nat → V) (err : V → Bool) (n : Nat) :
    card (fun i => err (states i)) n =
      ((List.range n).map states).countP err := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [card,List.range_succ,List.map_append,List.countP_append,ih]
    cases e : err (states n) <;> simp [e]

/-- A single test on the resident labels gives complementary error
counts even if the two rank orderings disagree at every label. -/
theorem same_decision (x y : Nat → V) (minus : V → Bool)
    (same : ((List.range n).map x).Perm ((List.range n).map y)) :
    card (fun i => minus (x i)) n + card (fun i => !(minus (y i))) n = n := by
  have complement (items : List V) :
      items.countP minus + items.countP (fun v => !(minus v)) = items.length := by
    induction items with
    | nil => rfl
    | cons j l ih =>
      cases e : minus j <;> simp [e] <;> omega
  rw [card_on_ranking,card_on_ranking y (fun v => !(minus v)),
    same.countP_eq minus,complement,List.length_map,List.length_range]

/-- Randomization with a finite seed independent of the hypothesis and
resident. Repeat seed labels to implement rational weights. Dividing
the two error totals by the number of seeds gives their averages. -/
theorem randomized_floor {I : Type} (seeds : List I)
    {w v : Nat → Int} (a : Ranked r n w) (b : Ranked r n v) (hr : 1 < r)
    (x y : Nat → V) (same : ((List.range n).map x).Perm ((List.range n).map y))
    (minus : I → V → Bool) :
    (seeds.length : Int) * (best r n * (total w n * total v n)) ≤
      (r^n-1) * S seeds (fun z =>
        errors w (fun i => minus z (x i)) n * total v n +
        errors v (fun i => !(minus z (y i))) n * total w n) := by
  rw [← sum_const,← sum_mul]
  exact sum_le _ (fun z _ => decision_bound hr a b _ _ (same_decision x y (minus z) same))

/-- One through seven states fail the target even under randomized
decisions. The rankings are two enumerations of the same residents. -/
theorem seven_randomized {I : Type} (seeds : List I) (nonempty : 0 < seeds.length)
    (lo : 1 ≤ n) (hi : n ≤ 7) {w v : Nat → Int}
    (a : Ranked 9 n w) (b : Ranked 9 n v) (x y : Nat → V)
    (same : ((List.range n).map x).Perm ((List.range n).map y))
    (minus : I → V → Bool) :
    154472 * (2*((seeds.length : Int) * total w n * total v n)) <
      10^9 * S seeds (fun z =>
        errors w (fun i => minus z (x i)) n * total v n +
        errors v (fun i => !(minus z (y i))) n * total w n) := by
  have h := randomized_floor seeds a b (by decide) x y same minus
  apply seven_floor lo hi (Int.mul_pos (by omega) a.mass) b.mass
  rw [show best 9 n * (seeds.length * total w n * total v n) =
    seeds.length * (best 9 n * (total w n * total v n)) by ac_rfl]
  exact h

end RankDecision
