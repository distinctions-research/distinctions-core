module

public import Distinctions.Observer.ReturnCarrierPorts

@[expose] public section

/-!
# Why do the two legs have to match?

Strip off the direct contacts before and after the middle interaction.
The remaining operator is a linear combination of the identity and the
target exchange. Commuting the generator past that operator detects the
difference of the two other angles on a single matrix element.
-/

noncomputable section
namespace Distinctions.Observer.ReturnCarrier
open Complex Real

section Algebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

omit [CompleteSpace R] in
theorem generator_commutes (H : R) (t : ℝ) : Commute H (pulse H t) :=
  ((Commute.refl H).smul_right _).exp_right ℂ

theorem strip {U V : R} (l r : ℝ) {z : ℂ}
    (goal : pulse U l * V * pulse U r = z • U) :
    V = z • (pulse U (-(l+r)) * U) := by
  have back : pulse U r * pulse U (-r) = 1 := by
    rw [← pulse_add, add_neg_cancel, pulse_zero]
  calc
    V = pulse U (-l) * (pulse U l * V * pulse U r) * pulse U (-r) := by
      rw [← mul_assoc, ← mul_assoc, pulse_undo, one_mul, mul_assoc, back, mul_one]
    _ = _ := by
      rw [goal, mul_smul_comm, smul_mul_assoc, mul_assoc,
        (generator_commutes U (-r)).eq, ← mul_assoc, ← pulse_add, ← neg_add]

theorem visible_generator {H U : R} {l r : ℝ} {z : ℂ} (swap : U * U = 1)
    (hz : z ≠ 0) (hc : Real.cos (l+r) ≠ 0)
    (goal : pulse U l * pulse H 1 * pulse U r = z • U) :
    Commute H U := by
  have h := (generator_commutes H 1).eq
  rw [strip l r goal, turn swap, add_mul, smul_mul_assoc, smul_mul_assoc,
    one_mul, swap, mul_smul_comm, smul_mul_assoc] at h
  replace h := smul_right_injective R hz h
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    smul_mul_assoc, mul_one, one_mul] at h
  exact smul_right_injective R (ofReal_ne_zero.mpr hc) (add_right_cancel h)

/-- On the range of P the phase is tripled. Off that range nothing moves. -/
theorem central_shape {P : R} (three : P * P = (3 : ℂ) • P) (t : ℝ) :
    pulse P t = 1 + ((Complex.exp (-t * I * 3) - 1) / 3) • P := by
  have live := pulse_eigen three t
  have dark : P * ((3 : ℂ) • (1 : R) - P) = (0 : ℂ) • ((3 : ℂ) • (1 : R) - P) := by
    rw [mul_sub, mul_smul_comm, mul_one, three, sub_self, zero_smul]
  have h := pulse_eigen dark t
  rw [mul_zero, Complex.exp_zero, one_smul, mul_sub, mul_smul_comm, mul_one, live] at h
  apply smul_right_injective R (by norm_num : (3 : ℂ) ≠ 0)
  change (3 : ℂ) • pulse P t = (3 : ℂ) • _
  rw [eq_add_of_sub_eq h]
  module

end Algebra

/-- One sufficient witness for equality of the two helper angles. -/
theorem equal_legs {h x y : ℝ} (comm : Commute (angles h x y) A) : x = y := by
  have t := congrArg (fun U : Gate => U excited third) comm.eq
  change ((h : ℂ) * 0 + (x : ℂ) * 1 + (y : ℂ) * 0 =
    (h : ℂ) * 0 + (x : ℂ) * 0 + (y : ℂ) * 1) at t
  simpa using t

theorem forced_match {l r h x y : ℝ} {z : ℂ} (hz : z ≠ 0)
    (short : 0 ≤ l+r ∧ l+r < π/2)
    (goal : pulse A l * pulse (angles h x y) 1 * pulse A r = z • A) : x = y := by
  have hc := Real.cos_pos_of_mem_Ioo (x := l+r) ⟨by linarith [short.1, Real.pi_pos],short.2⟩
  exact equal_legs (visible_generator swap_twice hz hc.ne' goal)

theorem collapse (l r h b : ℝ) :
    pulse A l * pulse (angles h b b) 1 * pulse A r =
      pulse K b * pulse A (l+h+r-b) := by
  rw [matched, ← mul_assoc, (pulse_commute withA b l).symm.eq, mul_assoc, mul_assoc,
    ← pulse_add A, ← pulse_add A, show l+(h-b+r) = l+h+r-b by ring]

/-- Evaluate the residual center on port three. It can neither be
created nor concealed by rotations of the first two ports. -/
theorem phase_tests {d b : ℝ} {z : ℂ} (hz : z ≠ 0)
    (goal : pulse K b * pulse A d = z • A) :
    Complex.exp (-b * I * 3) = 1 ∧ Real.cos d = 0 := by
  have eq := strip (U := A) (V := pulse K b) 0 d (z := z)
    (by rw [pulse_zero, one_mul, goal])
  rw [zero_add, turn swap_twice, central_shape three_times] at eq
  let k := (Complex.exp (-b * I * 3) - 1) / 3
  let c := (Real.cos d : ℂ)
  let s := (Real.sin d : ℂ) * I
  have t := congrArg (fun U : Gate => U excited third) eq
  change (0:ℂ) + k * (0+0+1) = z * (c * 0 + s * 0) at t
  have u := congrArg (fun U : Gate => U excited second) eq
  change (0:ℂ) + k * (1+0+0) = z * (c * 1 + s * 0) at u
  have hk : k = 0 := by simpa using t
  rw [hk] at u
  have hc : (0 : ℂ) = z * c := by simpa using u
  exact ⟨sub_eq_zero.mp ((div_eq_zero_iff.mp hk).resolve_right (by norm_num)),
    ofReal_eq_zero.mp ((mul_eq_zero.mp hc.symm).resolve_left hz)⟩

end Distinctions.Observer.ReturnCarrier
