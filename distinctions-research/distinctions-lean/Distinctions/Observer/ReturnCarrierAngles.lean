module

public import Distinctions.Observer.ReturnCarrierRigidity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section

/-!
# The angle lattice of an exact exchange

A short direct contact with one fixed middle generator has just one
admissible direct angle. Each helper leg is determined up to a whole
number of turns. The hypothesis here is delivery by the original pair
on all eight amplitudes, up to a nonzero common scalar.
-/

noncomputable section
namespace Distinctions.Observer.ReturnCarrier
open Complex Real

theorem lattice {a b : ℝ} (ha : 0 < a ∧ a < π / 2) (hb : 0 ≤ b)
    (center : Complex.exp (-b * I * 3) = 1) (dark : Real.cos (a-b) = 0) :
    a = π / 6 ∧ ∃ n : ℕ, b = 2 * π / 3 + n * (2 * π) := by
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp center
  obtain ⟨k,hk⟩ := Real.cos_eq_zero_iff.mp dark
  have eq : -3*b = (m:ℝ) * (2*π) := by
    have h := congrArg Complex.im hm
    simp [Complex.mul_im, Complex.mul_re] at h
    linarith
  let r : ℤ := -4*m + 6*k + 3
  have scale : (r:ℝ) * π = 6*a := by
    unfold r
    push_cast
    linarith
  have pos : 0 < (r:ℝ) :=
    pos_of_mul_pos_left (by rw [scale]; linarith [ha.1]) Real.pi_pos.le
  have small : (r:ℝ) < 3 := by
    apply lt_of_mul_lt_mul_right _ Real.pi_pos.le
    rw [scale]
    linarith [ha.2]
  have neg : (m:ℝ) ≤ 0 := by
    by_contra! h
    have bad := mul_pos h (show 0 < 2*π by linarith [Real.pi_pos])
    linarith
  have rp : 0 < r := by exact_mod_cast pos
  have rs : r < 3 := by exact_mod_cast small
  have mn : m ≤ 0 := by exact_mod_cast neg
  have one : r = 1 := by unfold r at *; omega
  rw [one, Int.cast_one] at scale
  refine ⟨by linarith, ?_⟩
  let n := ((-m-1)/3).toNat
  have value : m = -1 - 3*(n:ℤ) := by unfold n r at *; omega
  refine ⟨n, ?_⟩
  rw [value] at eq
  push_cast at eq
  linarith

theorem full_turns (n : ℕ) :
    pulse K (2 * π / 3 + n * (2 * π)) = 1 := by
  have h : 2 * π / 3 + n * (2 * π) = 2 * π / 3 + (3 * n : ℕ) * (2 * π / 3) := by
    push_cast
    ring
  have aux (j : ℕ) : pulse K (j * (2 * π / 3)) = 1 := by
    induction j with
    | zero => simp [pulse_zero]
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul, pulse_add, ih, period, one_mul]
  rw [h, pulse_add, period, one_mul, aux]

theorem prescribed (l r h : ℝ) (n : ℕ) (direct : l+h+r = π/6) :
    pulse A l * pulse (angles h (2*π/3+n*(2*π)) (2*π/3+n*(2*π))) 1 * pulse A r =
      I • A := by
  rw [collapse, direct, full_turns, one_mul,
    show π/6 - (2*π/3 + n*(2*π)) = -(π/2 + n*(2*π)) by ring, turn swap_twice,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  rw [← turn swap_twice]
  exact backwards swap_twice

/-- Exact full-state delivery, including the common phase, for a single
middle generator bracketed by direct contacts. -/
theorem exact_iff {l h r x y : ℝ} {z : ℂ}
    (outside : 0 ≤ l+r) (inside : 0 ≤ h)
    (direct : 0 < l+h+r ∧ l+h+r < π/2) (leg : 0 ≤ x) (phase : z ≠ 0) :
    pulse A l * pulse (angles h x y) 1 * pulse A r = z • A ↔
      x = y ∧ l+h+r = π/6 ∧ (∃ n : ℕ, x = 2*π/3 + n*(2*π)) ∧ z = I := by
  constructor
  · intro success
    have eq := forced_match phase ⟨outside, by linarith [direct.2]⟩ success
    subst y
    have flat := success
    rw [collapse] at flat
    obtain ⟨center,dark⟩ := phase_tests phase flat
    obtain ⟨alpha,n,beta⟩ := lattice direct leg center dark
    refine ⟨rfl, alpha, ⟨n,beta⟩, ?_⟩
    rw [beta, prescribed l r h n alpha] at success
    have port := congrArg (fun U : Gate => U excited second) success
    change I * 1 = z * 1 at port
    simpa using port.symm
  · rintro ⟨rfl,alpha,⟨n,beta⟩,rfl⟩
    rw [beta, prescribed l r h n alpha]

theorem cost {l h r x y : ℝ} {z : ℂ} (outside : 0 ≤ l+r) (inside : 0 ≤ h)
    (direct : 0 < l+h+r ∧ l+h+r < π/2) (leg : 0 ≤ x) (phase : z ≠ 0)
    (success : pulse A l * pulse (angles h x y) 1 * pulse A r = z • A) :
    3 * π / 2 ≤ l+h+r+x+y := by
  obtain ⟨xy,a,⟨n,b⟩,_⟩ := (exact_iff outside inside direct leg phase).mp success
  have extra := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ 2*π by linarith [Real.pi_pos])
  linarith

end Distinctions.Observer.ReturnCarrier
