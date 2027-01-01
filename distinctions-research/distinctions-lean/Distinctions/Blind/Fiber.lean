module

public import Distinctions.Physics.Gram

@[expose] public section

/-!
# Pure letters with two prescribed marginals

The amplitude matrix uses the first reader as its row index. In this
convention the second density is the transpose of the column Gram matrix.
Equal marginal data are exactly the orbit of one-wing unitaries commuting
with the first density. The argument also covers singular densities.
-/
noncomputable section
namespace Distinctions.Blind
open Matrix FiniteMatrixQuantum
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def joint (A : Matrix ι κ ℂ) : Op (ι × κ) :=
  of fun i j => A i.1 i.2 * star (A j.1 j.2)

def second (D : Op (ι × κ)) : Op κ := partialTrace (D.submatrix Prod.swap Prod.swap)

omit [Fintype ι] in
theorem first_joint (A : Matrix ι κ ℂ) :
    partialTrace (joint A) = A * Aᴴ := by
  ext i j
  simp [joint, Matrix.mul_apply]

omit [Fintype κ] in
theorem second_joint (A : Matrix ι κ ℂ) :
    second (joint A) = (Aᴴ * A)ᵀ := by
  ext i j
  simp [second, joint, Matrix.mul_apply, mul_comm]

theorem joint_density {A : Matrix ι κ ℂ} (h : trace (A * Aᴴ) = 1) : Density (joint A) := by
  constructor
  · let v : Matrix (ι × κ) Unit ℂ := of fun i _ => A i.1 i.2
    have hv : joint A = v * vᴴ := by
      ext i j
      simp [v, joint, mul_apply]
    rw [hv]
    exact posSemidef_self_mul_conjTranspose v
  · rw [← trace_partialTrace, first_joint, h]

variable [DecidableEq ι]

/-- A local reversible operation preserving the first marginal. -/
def Local (ρ U : Op ι) : Prop := Uᴴ * U = 1 ∧ U * ρ = ρ * U

theorem local_iff {U ρ : Op ι} (hu : Uᴴ * U = 1) :
    Local ρ U ↔ U * ρ * Uᴴ = ρ := by
  refine ⟨fun h => ?_, fun h => ⟨hu, ?_⟩⟩
  · rw [h.2, Matrix.mul_assoc, mul_eq_one_comm.mp hu, Matrix.mul_one]
  · rw [← h, Matrix.mul_assoc _ Uᴴ, hu, Matrix.mul_one, h]

omit [DecidableEq ι] in
private theorem support {A B : Matrix ι κ ℂ} {P : Op κ}
    (hp : Aᴴ * A * P * (Aᴴ * A) = Aᴴ * A) (hab : A * Aᴴ = B * Bᴴ) :
    A * P * Aᴴ * B = B := by
  classical
  have ha : A * P * Aᴴ * A = A := by
    have hz : A * (P * (Aᴴ * A) - 1) = 0 := by
      rw [← conjTranspose_mul_self_mul_eq_zero, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hp, sub_self]
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at hz
    exact hz
  have h : (A * P * Aᴴ - 1) * B = 0 := by
    rw [← mul_self_mul_conjTranspose_eq_zero, ← hab, ← Matrix.mul_assoc, Matrix.sub_mul, ha,
      Matrix.one_mul, sub_self, Matrix.zero_mul]
  rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h

/-- Extend the transfer by the identity on the common orthogonal complement. -/
theorem transfer {A B : Matrix ι κ ℂ} (hl : A * Aᴴ = B * Bᴴ)
    (hr : Aᴴ * A = Bᴴ * B) : ∃ U : Op ι, Local (A * Aᴴ) U ∧ U * A = B := by
  obtain ⟨P,hp⟩ := Physics.inner_inverse (Aᴴ * A)
  have hq : Aᴴ * A * Pᴴ * (Aᴴ * A) = Aᴴ * A := by
    have h := congrArg Matrix.conjTranspose hp
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using h
  let J := 1 - A * P * Aᴴ
  let U := B * P * Aᴴ + J
  have hd : Aᴴ * J = 0 := by
    have h := congrArg Matrix.conjTranspose (support hq rfl)
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] at h
    rw [show J = 1 - A * P * Aᴴ from rfl, Matrix.mul_sub,Matrix.mul_one]
    simp only [Matrix.mul_assoc, h, sub_self]
  have he : Bᴴ * J = 0 := by
    rw [← self_mul_conjTranspose_mul_eq_zero, ← hl, Matrix.mul_assoc,hd,Matrix.mul_zero]
  have hv : U * A = B := by
    have h := support (A:=B) (B:=B) (hr ▸ hp) rfl
    rw [Matrix.mul_assoc _ Bᴴ, ← hr] at h
    rw [show U = B * P * Aᴴ + J from rfl, Matrix.add_mul, Matrix.mul_assoc _ Aᴴ, h,
      show J = 1 - A * P * Aᴴ from rfl, Matrix.sub_mul, Matrix.one_mul, support hp rfl, sub_self, add_zero]
  have hw : Uᴴ * B = A := by
    have h := support hq (B:=A) rfl
    rw [Matrix.mul_assoc _ Aᴴ, hr] at h
    simp only [U,J,conjTranspose_add,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.add_mul, Matrix.sub_mul,Matrix.one_mul]
    rw [← Matrix.mul_assoc A Pᴴ, ← Matrix.mul_assoc A Pᴴ, support hq hl,
      Matrix.mul_assoc _ Bᴴ,h,sub_self,add_zero]
  have hunit : Uᴴ * U = 1 := by
    have hu : U * J = J := by
      unfold U
      rw [Matrix.add_mul, Matrix.mul_assoc _ Aᴴ,hd,Matrix.mul_zero,zero_add]
      change (1 - A * P * Aᴴ) * J = J
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc _ Aᴴ,hd,Matrix.mul_zero,sub_zero]
    have hv' : Uᴴ * J = J := by
      change (B * P * Aᴴ + (1 - A * P * Aᴴ))ᴴ * J = J
      simp only [conjTranspose_add,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,
        conjTranspose_conjTranspose,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,he,hd,
        Matrix.mul_zero,zero_add,sub_zero]
    calc
      _ = Uᴴ * U * (A * P * Aᴴ + J) := by simp [J]
      _ = A * P * Aᴴ + J := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ U A,
          hv,hw, Matrix.mul_assoc Uᴴ U J,hu,hv']
      _ = 1 := by simp [J]
  refine ⟨U,(local_iff hunit).mpr ?_,hv⟩
  rw [← Matrix.mul_assoc, hv, Matrix.mul_assoc, ← conjTranspose_mul, hv, hl]

theorem orbit_iff (A B : Matrix ι κ ℂ) :
    partialTrace (joint A) = partialTrace (joint B) ∧ second (joint A) = second (joint B) ↔
    ∃ U : Op ι, Local (partialTrace (joint A)) U ∧ U * A = B := by
  rw [first_joint, first_joint, second_joint, second_joint, transpose_inj]
  refine ⟨fun h => transfer h.1 h.2, ?_⟩
  rintro ⟨U,hu,rfl⟩
  constructor
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U A, (local_iff hu.1).mp hu]
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Aᴴ,hu.1,Matrix.mul_one]

end Distinctions.Blind
