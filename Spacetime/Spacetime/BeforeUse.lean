module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Gravity XV. Two algebraic cores only. The embedding is the port pullback.
Independent original input factors commute pairwise. No identity of the
second factor is fixed. The real transverse axis is a choice of qubit frame.
-/
namespace Distinctions.BeforeUse

variable {K B : Type*} [Field K] [CharZero K] [Ring B] [Algebra K B]

abbrev Port (k : Type*) := Matrix (Fin 2) (Fin 2) k
def z (k : Type*) [Field k] : Port k := !![1,0;0,-1]
def x (k : Type*) [Field k] : Port k := !![0,1;1,0]
def axis (c s : K) : Port K := c • z K + s • x K

omit [CharZero K] in
theorem pauli_span (M : Port K) :
    (2 : K) • M =
      (M 0 0 + M 1 1) • (1 : Port K) + (M 0 0 - M 1 1) • z K +
      (M 0 1 + M 1 0) • x K + (M 0 1 - M 1 0) • (z K * x K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [z, x] <;> ring

theorem no_commute {c s : K} (hs : s ≠ 0) :
    z K * axis c s ≠ axis c s * z K := by
  intro h
  have g := congrArg (fun A : Port K => A 0 1) h
  simp [axis, z, x, Matrix.mul_apply, Fin.sum_univ_two] at g
  exact (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hs)
    (by calc
      (2 : K) * s = s - -s := by ring
      _ = 0 := sub_eq_zero.mpr g)

theorem same_job_full_port {ι : Type*} (jobs : ι → Subalgebra K B)
    (independent : ∀ i j, i ≠ j → ∀ a ∈ jobs i, ∀ b ∈ jobs j, a * b = b * a)
    (u : Port K →ₐ[K] B) (faithful : Function.Injective u)
    {c s : K} (hs : s ≠ 0) {i j : ι}
    (old : u (z K) ∈ jobs i) (new : u (axis c s) ∈ jobs j) :
    i = j ∧ ∀ M, u M ∈ jobs i := by
  have hij : i = j := by
    by_contra h
    apply no_commute (c := c) hs
    apply faithful
    rw [map_mul, map_mul]
    exact independent i j h _ old _ new
  subst j
  refine ⟨rfl, ?_⟩
  have hx : u (x K) ∈ jobs i := by
    have g := (jobs i).smul_mem ((jobs i).sub_mem new ((jobs i).smul_mem old c)) s⁻¹
    simpa [axis, inv_smul_smul₀ hs] using g
  intro M
  have h2 : u ((2 : K) • M) ∈ jobs i := by
    rw [pauli_span, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      map_smul, map_one, map_mul]
    exact (jobs i).add_mem ((jobs i).add_mem ((jobs i).add_mem
      ((jobs i).smul_mem (jobs i).one_mem _) ((jobs i).smul_mem old _))
      ((jobs i).smul_mem hx _)) ((jobs i).smul_mem ((jobs i).mul_mem old hx) _)
  rw [map_smul] at h2
  simpa [inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)] using
    (jobs i).smul_mem h2 (2 : K)⁻¹

/-- E is the arrival effect, J the transported answer, P the launch parity.
The unnormalized form works even at zero arrival weight. -/
theorem arrival_trace (tr : B →ₗ[K] K) (cyc : ∀ a b, tr (a * b) = tr (b * a))
    (E J P : B) (s : K) (fix : E * J = J * E)
    (anti : J * P + P * J = (2 * s) • (1 : B)) :
    tr (E * (J * P)) = s * tr E := by
  have he : tr (E * (P * J)) = tr (E * (J * P)) := by
    rw [← mul_assoc E P J, cyc (E * P) J, ← mul_assoc J E P, ← fix, mul_assoc]
  have h := congrArg (fun y : B => tr (E * y)) anti
  change tr (E * (J * P + P * J)) = tr (E * ((2 * s) • (1 : B))) at h
  rw [mul_add, map_add, he, mul_smul_comm, mul_one, map_smul, smul_eq_mul] at h
  apply mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0)
  rw [two_mul, h, mul_assoc]

#print axioms same_job_full_port
#print axioms arrival_trace
end Distinctions.BeforeUse
