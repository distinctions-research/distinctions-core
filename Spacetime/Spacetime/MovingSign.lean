module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# A sign process with no finite mask moving at any speed

Recursion XVIII, §§30B–30D. A finite binary parity mask on the line can be shifted
to a polynomial. Both sides of each proposed return allow a further translation,
so the choice of origin is immaterial. The same law acts on signals or on the
transpose masks after choosing the direction of the formal delay accordingly.
This proves statements about masks and their finite supports. The statistical
interpretation requires the supplied fair independent bits and witness model.
-/

@[expose] public section
noncomputable section
namespace Distinctions.MovingSign

open Polynomial Function
abbrev R := (ZMod 2)[X]
abbrev Mask := R × R

def delay : R := X + 1

def pulse : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => pulse n + pulse (n+1) * delay

theorem delay_degree : IsMonicOfDegree delay 1 := by
  simpa [delay] using isMonicOfDegree_X_add_one (1 : ZMod 2)

theorem pulse_degree (n : ℕ) : IsMonicOfDegree (pulse (n+1)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pulse]
  | one => simpa [pulse] using delay_degree
  | more n h g =>
    rw [pulse]
    apply IsMonicOfDegree.add_left _ (g.mul delay_degree)
    rw [h.natDegree_eq]
    omega

/-- Multiplication by X changes the comparison from 1+X⁻¹ to 1+X,
a common reindexing of the input coordinates for all ages. -/
def question (n : ℕ) : R := pulse (n+1) * delay

theorem question_degree (n : ℕ) : IsMonicOfDegree (question n) (n+1) :=
  (pulse_degree n).mul delay_degree

/-- A maximal active index contributes a coefficient no earlier index can cancel. -/
theorem leading_independent (f : ℕ → R) (d : ℕ → ℕ)
    (mono : StrictMono d) (monic : ∀ n, IsMonicOfDegree (f n) (d n)) :
    LinearIndependent (ZMod 2) f := by
  rw [linearIndependent_iff']
  intro s g eq i hi
  by_contra h
  obtain ⟨j, hj, top⟩ := Finset.exists_max_image (s.filter fun k => g k ≠ 0) id
    ⟨i, Finset.mem_filter.mpr ⟨hi,h⟩⟩
  obtain ⟨js,gj⟩ := Finset.mem_filter.mp hj
  apply gj
  have c := congrArg (fun p : R => p.coeff (d j)) eq
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem j js, coeff_zero] at c
  · rw [AddMonoidAlgebra.coeff_smul_apply, ← (monic j).natDegree_eq, coeff_natDegree, (monic j).leadingCoeff_eq,
        smul_eq_mul, mul_one] at c
    exact c
  · intro k hk ne
    by_cases e : g k = 0
    · rw [e,zero_smul,coeff_zero]
    have lt : k < j := lt_of_le_of_ne (top k (Finset.mem_filter.mpr ⟨hk,e⟩)) ne
    have lt' := mono lt
    rw [← (monic k).natDegree_eq] at lt'
    rw [AddMonoidAlgebra.coeff_smul_apply, coeff_eq_zero_of_natDegree_lt lt', smul_zero]

theorem independent_ages : LinearIndependent (ZMod 2) question :=
  leading_independent question (fun n => n+1) (fun _ _ h => Nat.succ_lt_succ h) question_degree

theorem independent_sites (n : ℕ) :
    LinearIndependent (ZMod 2) (fun i : ℕ => X ^ i * question n) :=
  leading_independent _ (fun i => i + (n+1)) (fun _ _ h => Nat.add_lt_add_right h _)
    (fun i => (isMonicOfDegree_X_pow (ZMod 2) i).mul (question_degree n))

def tick (v : Mask) : Mask := (v.2, v.1 + delay * v.2)
def undo (v : Mask) : Mask := (v.2 + delay * v.1, v.1)

theorem inverse : LeftInverse undo tick := by
  intro v
  simp [undo,tick,add_assoc,CharTwo.add_self_eq_zero]

theorem inverse' : LeftInverse tick undo := by
  intro v
  simp [undo,tick,add_assoc,CharTwo.add_self_eq_zero]

theorem initialized (n : ℕ) : tick^[n+1] (1,0) = (pulse n, pulse (n+1)) := by
  induction n with
  | zero => simp [tick,pulse]
  | succ n h =>
    rw [iterate_succ_apply',h]
    simp only [tick,pulse,mul_comm delay]

theorem advance (v : Mask) : tick v + undo v = delay • v := by
  apply Prod.ext <;> simp [tick,undo,← add_assoc,CharTwo.add_self_eq_zero,
    add_comm]

theorem twice (v : Mask) : tick (tick v) = v + delay • tick v := by
  simp [tick, Prod.ext_iff]

theorem twice_back (v : Mask) : undo (undo v) = v + delay • undo v := by
  simp [undo, Prod.ext_iff]

/-- No eigenvalue extension is needed. The sum of a forward and a backward
iterate is the very same comparison polynomial that controls independence. -/
theorem symmetric (n : ℕ) (v : Mask) :
    tick^[n] v + undo^[n] v = (pulse n * delay) • v := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [pulse, Prod.ext_iff,CharTwo.add_self_eq_zero]
  | one => simpa [pulse] using advance v
  | more n h g =>
    rw [iterate_succ_apply', iterate_succ_apply' undo,
        iterate_succ_apply' tick, iterate_succ_apply' undo, twice, twice_back,
        add_add_add_comm, h, ← smul_add, ← iterate_succ_apply' tick, ← iterate_succ_apply' undo,
        g, smul_smul, ← add_smul, pulse, add_mul, mul_comm delay, mul_assoc]

theorem undo_shift (n : ℕ) (a : R) (v : Mask) :
    undo^[n] (a • v) = a • undo^[n] v := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [iterate_succ_apply', iterate_succ_apply' undo n v,h]
    simp [undo, mul_add, mul_left_comm]

theorem tick_shift (n : ℕ) (a : R) (v : Mask) :
    tick^[n] (a • v) = a • tick^[n] v := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [iterate_succ_apply', iterate_succ_apply' tick n v,h]
    simp [tick, mul_add, mul_left_comm]

theorem polynomial_test (q : R) (hq : q ≠ 0) (i j : ℕ) :
    ((X : R)^i * X^j) * q ≠ X^j * X^j + X^i * X^i := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa [CharTwo.add_self_eq_zero] using hq
    | succ j =>
      intro h
      have e := congrArg (Polynomial.eval (0 : ZMod 2)) h
      simp at e
  | succ i ih =>
    cases j with
    | zero =>
      intro h
      have e := congrArg (Polynomial.eval (0 : ZMod 2)) h
      simp at e
    | succ j =>
      intro h
      apply ih j
      apply mul_right_cancel₀ (mul_ne_zero (X_ne_zero (R := ZMod 2)) X_ne_zero)
      rw [pow_succ,pow_succ, mul_mul_mul_comm, mul_mul_mul_comm (X ^ j),
          mul_mul_mul_comm (X ^ i) X, ← add_mul, mul_right_comm] at h
      exact h

/-- Neither sign of translation admits a nonzero returning mask. -/
theorem no_translation (k i j : ℕ) (hk : 0 < k) (v : Mask)
    (h : ((X : R)^i) • tick^[k] v = ((X : R)^j) • v) : v = 0 := by
  by_contra hv
  have back : ((X : R)^j) • undo^[k] v = ((X : R)^i) • v := by
    have e := congrArg (undo^[k]) h
    rw [undo_shift, inverse.iterate k v, undo_shift] at e
    exact e.symm
  have nz : pulse k * delay ≠ 0 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact (question_degree t).ne_zero
  apply polynomial_test _ nz i j
  apply smul_left_injective R hv
  change _ • v = _ • v
  rw [mul_smul, ← symmetric, smul_add, mul_comm ((X:R)^i), mul_smul, h,
      mul_comm ((X:R)^j) (X^i), mul_smul, back, add_smul, mul_smul, mul_smul]

/-- Even a finite menu of masks with individually chosen positive waiting times
and individually chosen displacements cannot carry a persistent nonzero question.
The menu need not be permuted and the available successor need not be unique. -/
theorem no_finite_menu {ι : Type*} [Finite ι] (v : ι → Mask)
    (closed : ∀ t, ∃ s k i j, 0 < k ∧ ((X : R)^i) • tick^[k] (v t) = ((X : R)^j) • v s)
    (t : ι) : v t = 0 := by
  choose f K I J positive hop using closed
  have chain (s : ι) (n : ℕ) : ∃ k i j : ℕ, n ≤ k ∧
      ((X : R)^i) • tick^[k] (v s) = ((X : R)^j) • v (f^[n] s) := by
    induction n with
    | zero => exact ⟨0,0,0,le_rfl,rfl⟩
    | succ n ih =>
      obtain ⟨k,i,j,large,e⟩ := ih
      let u := f^[n] s
      refine ⟨K u + k, I u + i, j + J u, ?_, ?_⟩
      · have := positive u
        omega
      · rw [pow_add, pow_add, mul_smul, iterate_add_apply, ← tick_shift, e,
            tick_shift,smul_comm,iterate_succ_apply',mul_smul]
        exact congrArg (fun w => ((X : R)^j) • w) (hop u)
  have cycle (m n : ℕ) (lt : m < n) (e : f^[m] t = f^[n] t) : v t = 0 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lt.le
    rw [Nat.add_comm,iterate_add_apply] at e
    obtain ⟨k,i,j,hk,a⟩ := chain (f^[m] t) r
    rw [← e] at a
    have zero := no_translation k i j (by omega) _ a
    obtain ⟨l,p,q,_,b⟩ := chain t m
    rw [zero,smul_zero] at b
    have eq : tick^[l] (v t) = 0 := (smul_eq_zero.mp b).resolve_left (pow_ne_zero _ X_ne_zero)
    apply (inverse.iterate l).injective
    rw [eq]
    exact (Function.iterate_fixed (show tick 0 = 0 by simp [tick, Prod.ext_iff]) l).symm
  obtain ⟨m,n,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => f^[m] t)
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact cycle m n lt e
  · exact cycle n m lt e.symm

end Distinctions.MovingSign
