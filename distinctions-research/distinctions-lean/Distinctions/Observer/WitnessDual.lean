module

public import Distinctions.Observer.WitnessStates
public import Distinctions.Observer.WitnessCore

@[expose] public section

/-!
# Recovering an observable from its readings

The range of a finite-dimensional space of reports is closed for pointwise
convergence, even on an infinite space of preparations.
-/
namespace Distinctions.Observer.Witness.Dual
open Matrix Filter Topology
noncomputable section
variable {n X : Type} [Fintype n] [DecidableEq n] {A B : Mat n}

theorem positive_tests (p : A.PosSemidef) (q : B.PosSemidef) :
    0 ≤ (A*B).trace := by
  obtain ⟨U,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp p
  rw [trace_mul_cycle, trace_mul_comm (B * Uᴴ), ← mul_assoc]
  by_cases e : U * B * Uᴴ = 0
  · rw [e, trace_zero]
  · exact (trace_pos (q.mul_mul_conjTranspose_same U) e).le

def ray (v : n → ℝ) : Mat n := Matrix.of fun i j => v i * v j

omit [DecidableEq n] in
theorem ray_positive (v : n → ℝ) : PosSemidef (ray v) := by
  let R : Matrix Unit n ℝ := Matrix.of fun _ j => v j
  have eq : ray v = Rᴴ * R := by
    ext i j
    simp [R, ray, Matrix.mul_apply]
  rw [eq]
  have p : (1 : Matrix Unit Unit ℝ).PosSemidef := by
    apply posSemidef_iff_eq_transpose_mul_self.mpr
    exact ⟨1,by simp⟩
  simpa using p.conjTranspose_mul_mul_same R

omit [DecidableEq n] in
theorem ray_reads (v : n → ℝ) :
    (ray v * A).trace = star v ⬝ᵥ A *ᵥ v := by
  rw [trace_mul_comm, star_trivial]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, ray, of_apply, dotProduct,
    mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem test_positive (s : A.IsHermitian)
    (all : ∀ B : Mat n, State B → 0 ≤ (B*A).trace) : A.PosSemidef := by
  refine ⟨s,fun v => ?_⟩
  rw [← ray_reads]
  by_cases e : ray v = 0
  · rw [e, zero_mul, trace_zero]
  have z := all _ (normalized (ray_positive v) e)
  rw [normState, Matrix.smul_mul, trace_smul, smul_eq_mul] at z
  exact nonneg_of_mul_nonneg_right z (inv_pos.mpr (trace_pos (ray_positive v) e))

variable (ρ : X → Mat n)
def Full : Prop := ∀ A, State A → ∃ x, ρ x = A

theorem separates (full : Full ρ) (a : A.IsHermitian) (b : B.IsHermitian)
    (eq : ∀ x, (ρ x * A).trace = (ρ x * B).trace) : A = B := by
  have p : (A-B).PosSemidef := by
    apply test_positive (a.sub b)
    intro Z h
    obtain ⟨x,rfl⟩ := full Z h
    rw [mul_sub, trace_sub, eq, sub_self]
  have q : (B-A).PosSemidef := by
    apply test_positive (b.sub a)
    intro Z h
    obtain ⟨x,rfl⟩ := full Z h
    rw [mul_sub, trace_sub, eq, sub_self]
  have e := kill (K := 1) p q (by rw [mul_one]; abel)
  rwa [mul_one, sub_eq_zero] at e

def sym (n : Type) : Submodule ℝ (Mat n) where
  carrier := {M | M.IsHermitian}
  zero_mem' := by change (0 : Mat n)ᴴ = 0; simp
  add_mem' := fun {_ _} a b => IsHermitian.add a b
  smul_mem' r M h := by
    change M.IsHermitian at h
    change (r • M)ᴴ = r • M
    rw [conjTranspose_smul, star_trivial, h.eq]

def eval : sym n →ₗ[ℝ] (X → ℝ) where
  toFun A x := (ρ x * A.val).trace
  map_add' A B := by ext; simp [mul_add]
  map_smul' r A := by ext; simp [Matrix.mul_smul]

/-- Every report after one step has a linear representative on the input. -/
def Pulls (T : X → X) : Prop :=
  ∀ A : Mat n, ∃ B : Mat n, B.IsHermitian ∧ ∀ x, (ρ x * B).trace = (ρ (T x) * A).trace

omit [DecidableEq n] in
theorem powers {T : X → X} (h : Pulls ρ T) (m : ℕ) : Pulls ρ (T^[m+1]) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro A
    obtain ⟨B,_,b⟩ := ih A
    obtain ⟨C,s,c⟩ := h B
    exact ⟨C,s,fun x => (c x).trans (b (T x))⟩

omit [DecidableEq n] in
theorem recurrent [MetricSpace X] {T : X → X} (R : Core.Return T)
    (readable : ∀ A : Mat n, Continuous fun x => (ρ x * A).trace)
    (one : Pulls ρ T) : Pulls ρ R.P := by
  classical
  intro A
  let f (x : X) := (ρ (R.P x) * A).trace
  have lim : Tendsto (fun m x => (ρ (T^[R.q m] x) * A).trace) atTop (𝓝 f) :=
    tendsto_pi_nhds.mpr fun x => ((readable A).tendsto _).comp (R.limit.tendsto_at x)
  have mem : f ∈ LinearMap.range (eval ρ) := by
    apply (LinearMap.range (eval ρ)).closed_of_finiteDimensional.mem_of_tendsto lim
    filter_upwards [R.late.eventually (eventually_ge_atTop 1)] with m ge
    obtain ⟨B,s,p⟩ := powers ρ one (R.q m-1) A
    rw [Nat.sub_add_cancel ge] at p
    exact ⟨⟨B,s⟩,funext p⟩
  obtain ⟨B,b⟩ := mem
  exact ⟨B.val,B.property,congrFun b⟩

theorem adjoint {P : X → X} (full : Full ρ) (valid : ∀ x, State (ρ x))
    (pull : Pulls ρ P) :
    ∃ U : Channel n, (∀ A, (U.Q A).IsHermitian) ∧
      ∀ A x, (ρ x * U.Q A).trace = (ρ (P x) * A).trace := by
  choose Q symm read using pull
  let L : Mat n →ₗ[ℝ] Mat n := {
    toFun := Q
    map_add' := fun A B => by
      apply separates ρ full (symm _) ((symm A).add (symm B))
      intro x
      rw [read, mul_add, trace_add, mul_add, trace_add, read, read]
    map_smul' := fun r A => by
      change Q (r • A) = r • Q A
      apply separates ρ full (symm _)
      · show (r • Q A)ᴴ = _
        rw [conjTranspose_smul, star_trivial, (symm _).eq]
      · intro x
        rw [read, Matrix.mul_smul, trace_smul, Matrix.mul_smul, trace_smul, read] }
  have unit : L 1 = 1 := by
    apply separates ρ full (symm _) isHermitian_one
    intro x
    rw [read, mul_one, mul_one, (valid _).2, (valid _).2]
  have positive : ∀ {A}, PosSemidef A → PosSemidef (L A) := by
    intro A a
    apply test_positive (symm A)
    intro B b
    obtain ⟨x,rfl⟩ := full B b
    rw [read]
    exact positive_tests (valid _).1 a
  exact ⟨⟨L,unit,positive⟩,symm,read⟩

end
end Distinctions.Observer.Witness.Dual
