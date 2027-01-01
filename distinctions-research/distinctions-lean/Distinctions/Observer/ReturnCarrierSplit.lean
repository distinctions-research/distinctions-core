module

public import Distinctions.Observer.ReturnCarrierQubits
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A split with no timing convention

The direct angle and the common angle on the other two legs can be
scheduled independently. Only their sums enter the final operator. At
the halfway value of the common angle every carrier has positive
excitation weight, regardless of the direct angle accumulated so far.
-/

noncomputable section
namespace Distinctions.Observer.ReturnCarrier
open Complex Real

/-- An ordered list of pairs of integrated angles. Entries are applied from the head. -/
def run : List (ℝ × ℝ) → Gate
  | [] => 1
  | (a,b) :: rest => run rest * pulse (angles a b b) 1

theorem timing (l : List (ℝ × ℝ)) :
    run l = pulse K (l.map Prod.snd).sum *
      pulse A ((l.map Prod.fst).sum - (l.map Prod.snd).sum) := by
  induction l with
  | nil => simp [run, pulse_zero]
  | cons p rest ih =>
    rcases p with ⟨a,b⟩
    simp only [run, ih, matched, List.map_cons, List.sum_cons]
    let t := (rest.map Prod.fst).sum - (rest.map Prod.snd).sum
    rw [show a + (rest.map Prod.fst).sum - (b + (rest.map Prod.snd).sum) =
         t + (a-b) by unfold t; ring,
      add_comm b _, pulse_add K, pulse_add A, mul_assoc, mul_assoc,
      ← mul_assoc (pulse A _), (pulse_commute withA b t).symm.eq, mul_assoc (pulse K b)]

section Spectrum
variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

theorem backwards {U : R} (h : U * U = 1) :
    pulse U (-(π / 2)) = I • U := by
  calc
    pulse U (-(π / 2)) = pulse U (-(π / 2)) * (pulse U (π / 2) * (I • U)) := by
      rw [swap_pulse h, smul_mul_assoc, mul_smul_comm I, h, smul_smul, neg_mul,
        I_mul_I, neg_neg, one_smul, mul_one]
    _ = _ := by rw [← mul_assoc, pulse_undo, one_mul]

theorem reflect {P : R} (three_times : P * P = (3 : ℂ) • P) : pulse P (π / 3) = 1 - (2/3 : ℂ) • P := by
  have live := pulse_eigen three_times (π / 3)
  rw [show (-(↑(π / 3 : ℝ) : ℂ) * I * 3) = -(π * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, neg_smul, one_smul] at live
  have dark : P * ((3 : ℂ) • (1 : R) - P) = (0 : ℂ) • ((3 : ℂ) • (1 : R) - P) := by
    rw [mul_sub, mul_smul_comm, mul_one, three_times, sub_self, zero_smul]
  have c := pulse_eigen dark (π / 3)
  rw [mul_zero, Complex.exp_zero, one_smul, mul_sub, mul_smul_comm, mul_one, live] at c
  apply smul_right_injective R (by norm_num : (3 : ℂ) ≠ 0)
  rw [sub_neg_eq_add] at c
  change (3 : ℂ) • pulse P (π / 3) = (3 : ℂ) • ((1 : R) - (2/3 : ℂ) • P)
  rw [eq_sub_of_add_eq c]
  module

theorem turn {U : R} (swap_twice : U * U = 1) (d : ℝ) :
    pulse U (-d) = (Real.cos d : ℂ) • (1 : R) + ((Real.sin d : ℂ)*I) • U := by
  have plus : U * (1 + U) = (1 : ℂ) • (1 + U) := by
    rw [mul_add, mul_one, swap_twice, one_smul, add_comm]
  have minus : U * (1 - U) = (-1 : ℂ) • (1 - U) := by
    rw [mul_sub, mul_one, swap_twice, neg_smul, one_smul, neg_sub]
  have p := pulse_eigen plus (-d)
  have m := pulse_eigen minus (-d)
  rw [mul_one, ofReal_neg, neg_neg, Complex.exp_mul_I, mul_add, mul_one] at p
  rw [mul_neg_one, ← neg_mul, neg_neg, Complex.exp_mul_I, ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, mul_sub, mul_one] at m
  calc
    pulse U (-d) = (1/2 : ℂ) • ((pulse U (-d) + pulse U (-d) * U) +
        (pulse U (-d) - pulse U (-d) * U)) := by module
    _ = _ := by rw [p, m, ofReal_cos, ofReal_sin]; module

theorem split_action {P U : R} (three : P * P = (3 : ℂ) • P)
    (swap : U * U = 1) (absorb : P * U = P) (d : ℝ) :
    pulse P (π / 3) * pulse U (-d) =
      ((Real.cos d : ℂ) • (1 : R) + ((Real.sin d : ℂ) * I) • U) -
      ((2/3 : ℂ) * ((Real.cos d : ℂ) + (Real.sin d : ℂ)*I)) • P := by
  rw [reflect three, turn swap, sub_mul, one_mul, smul_mul_assoc, mul_add,
    mul_smul_comm, mul_one, mul_smul_comm, absorb]
  module

end Spectrum

theorem delivery (l : List (ℝ × ℝ))
    (direct : (l.map Prod.fst).sum = π / 6) (legs : (l.map Prod.snd).sum = 2 * π / 3) :
    run l = I • A := by
  rw [timing, legs, direct, period, one_mul, show π / 6 - 2 * π / 3 = -(π / 2) by ring]
  exact backwards swap_twice

theorem at_split (l : List (ℝ × ℝ)) (legs : (l.map Prod.snd).sum = π / 3)
    (d : ℝ) (offset : d = π / 3 - (l.map Prod.fst).sum) :
    run l = ((Real.cos d : ℂ) • (1 : Gate) + ((Real.sin d : ℂ) * I) • A) -
      ((2/3 : ℂ) * ((Real.cos d : ℂ) + (Real.sin d : ℂ)*I)) • K := by
  rw [timing, legs, show (l.map Prod.fst).sum - π / 3 = -d by rw [offset, neg_sub]]
  exact split_action three_times swap_twice central_right.1 d

end Distinctions.Observer.ReturnCarrier
