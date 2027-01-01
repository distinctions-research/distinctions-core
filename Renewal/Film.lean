module

public import Flux

@[expose] public section

/-!
# What a reversible film can reveal

How Far a Beginning Can Reach, CMI–IV. Fix a midpoint. Sample two
independent half histories x,y from the same list, reversing the first
to form the film. Copies implement rational weights. Reversal swaps x,y.
The preparation multiplies its equilibrium weight by the density a x
at the initial endpoint. A test may inspect the entire ordered pair.

The rank is the signed count below minus above. Its second moment has an
exact correction for ties. After rescaling the rank by the list length,
three times its mean square is one minus the probability that three
independent endpoint densities all agree.
-/

namespace Film
open Seed
variable {A B : Type}

theorem swap_sum (xs : List A) (ys : List B) (f : A → B → Int) :
    S xs (fun x => S ys (f x)) = S ys (fun y => S xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    have empty (g : A → Int) : S [] g = 0 := rfl
    simp only [empty, sum_const, Int.mul_zero]
  | cons x xs ih => simp only [sum_cons, sum_add, ih]

theorem scalar_right (xs : List A) (f : A → Int) (c : Int) :
    S xs (fun x => f x * c) = S xs f * c := by
  simp only [Int.mul_comm _ c, sum_mul]

def both (xs : List A) (f : A → A → Int) : Int :=
  S xs fun x => S xs (f x)

theorem reversed_order (xs : List A) (f : A → A → Int) :
    both xs f = both xs (fun x y => f y x) := swap_sum xs xs f

theorem split_pair (xs : List A) (f g : A → Int) :
    both xs (fun x y => f x * g y) = S xs f * S xs g := by
  simp only [both, sum_mul, scalar_right]

/-- The prepared and reversed weights on the same oriented sample. -/
theorem reverse_density (xs : List A) (a : A → Int) (test : A → A → Int) :
    both xs (fun x y => a x * test y x) = both xs (fun x y => a y * test x y) :=
  reversed_order xs _

def cmp (a b : Int) : Int := if a < b then -1 else if b < a then 1 else 0
def tie (a b : Int) : Int := if a = b then 1 else 0

theorem compare_attains (a b : Int) :
    (a - b) * cmp a b = ((a-b).natAbs : Int) := by
  unfold cmp
  split
  · rw [Int.mul_neg,Int.mul_one]; omega
  split
  · rw [Int.mul_one]; omega
  · rw [Int.mul_zero]; omega

theorem compare_odd (a b : Int) : cmp b a = -cmp a b := by
  unfold cmp
  split <;> split <;> omega

def rank (xs : List A) (a : A → Int) (x : A) :=
  S xs (fun y => cmp (a x) (a y))

def tied (xs : List A) (a : A → Int) (x : A) :=
  S xs (fun y => tie (a x) (a y))

def gap (xs : List A) (a : A → Int) :=
  both xs (fun x y => ((a x - a y).natAbs : Int))

/-- A signed test has no advantage over comparing the endpoint densities. -/
theorem endpoint_optimal (xs : List A) (a : A → Int) (test : A → A → Int)
    (bounded : ∀ x y, -1 ≤ test x y ∧ test x y ≤ 1) :
    both xs (fun x y => a x * test x y) - both xs (fun x y => a x * test y x) ≤
      gap xs a := by
  rw [reverse_density xs a test]
  unfold gap both
  rw [← sum_sub]
  apply sum_le
  intro x _
  rw [← sum_sub]
  apply sum_le
  intro y _
  rw [← Int.sub_mul]
  obtain ⟨lo,hi⟩ := bounded x y
  have h : test x y = -1 ∨ test x y = 0 ∨ test x y = 1 := by omega
  rcases h with h|h|h <;> rw [h] <;> simp only [Int.mul_neg,Int.mul_one,Int.mul_zero] <;> omega

/-- Center the density by any constant. After division by twice the number of
ordered pairs the gap gives this midpoint's contribution before averaging. -/
theorem rank_identity (xs : List A) (a : A → Int) (m : Int) :
    2 * pair xs (fun x => a x - m) (rank xs a) = gap xs a := by
  let f := fun x y => (a x - m) * cmp (a x) (a y)
  have e : pair xs (fun x => a x - m) (rank xs a) = both xs f := by
    simp only [pair, rank, both, f, sum_mul]
  have d (x y : A) : f x y + f y x = ((a x - a y).natAbs : Int) := by
    unfold f
    rw [compare_odd (a x), Int.mul_neg, ← Int.sub_eq_add_neg, ← Int.sub_mul,
        show a x - m - (a y - m) = a x - a y by omega, compare_attains]
  rw [e, twice]
  have j : both xs f + both xs (fun x y => f y x) = gap xs a := by
    unfold gap both
    simp only [← sum_add,d]
  rwa [← reversed_order xs f] at j

def triple (xs : List A) (f : A → A → A → Int) :=
  S xs fun x => both xs (f x)

theorem rotate_triple (xs : List A) (f : A → A → A → Int) :
    triple xs (fun x y z => f y z x) = triple xs f := by
  unfold triple both
  rw [swap_sum xs xs]
  exact congrArg (S xs) (funext fun y => swap_sum xs xs (fun x z => f y z x))

theorem split_triple (xs : List A) (g : A → A → Int) :
    triple xs (fun x y z => g x y * g x z) = Q xs (fun x => S xs (g x)) := by
  simp only [triple,split_pair,Q,sq]

theorem comparison_triangle (a b c : Int) :
    cmp a b * cmp a c + cmp b c * cmp b a + cmp c a * cmp c b +
      tie a b * tie a c = 1 := by
  rcases Int.lt_trichotomy a b with h|h|h <;>
    rcases Int.lt_trichotomy a c with j|j|j <;>
    rcases Int.lt_trichotomy b c with k|k|k <;>
    first | omega | simp (disch := omega) [cmp,tie, ite_eq_left, ite_eq_right]

theorem rank_second_moment (xs : List A) (a : A → Int) :
    3 * Q xs (rank xs a) + Q xs (tied xs a) =
      (xs.length : Int) * (xs.length * (xs.length : Int)) := by
  let f := fun x y z => cmp (a x) (a y) * cmp (a x) (a z)
  let g := fun x y z => f y z x
  let h := fun x y z => g y z x
  let k := fun x y z => tie (a x) (a y) * tie (a x) (a z)
  have d : triple xs f + triple xs g + triple xs h + triple xs k =
      triple xs (fun _ _ _ => 1) := by
    have p (x y z : A) : f x y z + g x y z + h x y z + k x y z = 1 :=
      comparison_triangle _ _ _
    simp only [triple,both,← sum_add,p]
  have b : triple xs g = triple xs f := rotate_triple xs f
  have c : triple xs h = triple xs g := rotate_triple xs g
  have r : triple xs f = Q xs (rank xs a) :=
    split_triple xs (fun x y => cmp (a x) (a y))
  have t : triple xs k = Q xs (tied xs a) :=
    split_triple xs (fun x y => tie (a x) (a y))
  rw [c,b,r,t] at d
  have e : triple xs (fun _ _ _ => 1) =
      (xs.length : Int) * (xs.length * (xs.length : Int)) := by
    simp only [triple,both,sum_const,Int.mul_one]
  omega

theorem comparator_value (xs : List A) (a : A → Int) :
    let t := fun x y => cmp (a x) (a y)
    both xs (fun x y => a x * t x y) - both xs (fun x y => a x * t y x) =
      gap xs a := by
  intro t
  rw [reverse_density xs a t]
  have p (x y : A) : a x * t x y - a y * t x y = ((a x - a y).natAbs : Int) := by
    rw [← Int.sub_mul]
    exact compare_attains _ _
  simp only [gap,both,← sum_sub,p]

/-- Given the midpoint of the intervening gap, read the early segment
backward from one half history and the late segment from the other.
The same reversal-odd score has a nonpositive cross moment. -/
theorem odd_repeat (xs : List A) (outward inward : A → Int)
    (odd : ∀ x, inward x = -outward x) :
    both xs (fun x y => inward x * outward y) = -sq (S xs outward) := by
  have e : S xs inward = -S xs outward := by
    have h := sum_mul xs (-1) outward
    simp only [Int.neg_mul, Int.one_mul] at h
    rw [show inward = fun x => -outward x from funext odd]
    exact h
  rw [split_pair,e,Int.neg_mul,sq]

theorem odd_anticorrelation (xs : List A) (outward inward : A → Int)
    (odd : ∀ x, inward x = -outward x) :
    both xs (fun x y => inward x * outward y) ≤ 0 := by
  rw [odd_repeat xs outward inward odd]
  have := sq_nn (S xs outward)
  omega

end Film
