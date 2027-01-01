module

public import Distinctions.Physics.Product
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# Binary tests depend only on a family's Gram matrix

No linear independence or ambient dimension inequality is required. An
algebraic generalized inverse gives a partial isometry in either direction,
even when some of the input vectors coincide.
-/

noncomputable section
namespace Distinctions.Physics
open Matrix FiniteMatrixQuantum
open scoped ComplexOrder
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]

theorem inner_inverse (G : Op n) : ∃ P : Op n, G * P * G = G := by
  classical
  let f := toLin' G
  obtain ⟨r, hr⟩ := Module.projective_lifting_property f.rangeRestrict
    (LinearMap.id : LinearMap.range f →ₗ[ℂ] LinearMap.range f)
    (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict f))
  obtain ⟨p, hp⟩ := LinearMap.exists_extend r
  refine ⟨toLin'.symm p, toLin'.injective ?_⟩
  rw [toLin'_mul, toLin'_mul, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro v
  have h := DFunLike.congr_fun hr (f.rangeRestrict v)
  rw [← hp] at h
  exact congrArg Subtype.val h

private theorem gram_action (U : Matrix ι n ℂ) (V : Matrix κ n ℂ)
    (h : Uᴴ * U = Vᴴ * V) {P : Op n} (hp : Uᴴ * U * P * (Uᴴ * U) = Uᴴ * U) :
    U * P * Vᴴ * V = U := by
  classical
  have z : U * (P * (Uᴴ * U) - 1) = 0 := by
    rw [← conjTranspose_mul_self_mul_eq_zero, mul_sub, mul_one, ← Matrix.mul_assoc, hp, sub_self]
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at z
  rw [Matrix.mul_assoc, ← h, Matrix.mul_assoc, z]

theorem gram_transport (U : Matrix ι n ℂ) (V : Matrix κ n ℂ) (h : Uᴴ * U = Vᴴ * V) :
    ∃ W : Matrix ι κ ℂ, W * V = U ∧ Wᴴ * U = V ∧ W * Wᴴ * W = W := by
  obtain ⟨P, hp⟩ := inner_inverse (Uᴴ * U)
  let W := U * P * Vᴴ
  have hu : W * V = U := gram_action U V h hp
  have hv : Wᴴ * U = V := by
    have hp' := congrArg Matrix.conjTranspose hp
    simp only [conjTranspose_mul, conjTranspose_conjTranspose] at hp'
    rw [← Matrix.mul_assoc, h] at hp'
    unfold W
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul, ← Matrix.mul_assoc]
    exact gram_action V U h.symm hp'
  refine ⟨W, hu, hv, ?_⟩
  calc
    W * Wᴴ * W = W * Wᴴ * U * P * Vᴴ := by
      change W * Wᴴ * (U * P * Vᴴ) = _
      simp only [Matrix.mul_assoc]
    _ = W := by rw [Matrix.mul_assoc W, hv, hu]

variable [DecidableEq ι] [DecidableEq κ]

theorem binary_compress {W : Matrix ι κ ℂ} (hW : W * Wᴴ * W = W)
    {A : Op ι} (hA : Binary A) : Binary (Wᴴ * A * W) := by
  have hz : (1 - Wᴴ * W).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (1 - Wᴴ * W)
    have id : (Wᴴ * W) * (Wᴴ * W) = Wᴴ * W := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc Wᴴ W, Matrix.mul_assoc Wᴴ, hW]
    rwa [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
      sub_mul, one_mul, mul_sub, mul_one, id, sub_self, sub_zero] at h
  constructor
  · have h := hz.add (hA.plus.conjTranspose_mul_mul_same W)
    rwa [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, ← add_assoc, sub_add_cancel] at h
  · have h := hz.add (hA.minus.conjTranspose_mul_mul_same W)
    rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← add_sub_assoc, sub_add_cancel] at h

theorem gram_test {U : Matrix ι n ℂ} {V : Matrix κ n ℂ} (h : Uᴴ * U = Vᴴ * V)
    {A : Op ι} (hA : Binary A) : ∃ B : Op κ, Binary B ∧ Vᴴ * B * V = Uᴴ * A * U := by
  obtain ⟨W, hw, _, hp⟩ := gram_transport U V h
  refine ⟨_, binary_compress hp hA, ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, hw,
    Matrix.mul_assoc _ W V, hw]

end Distinctions.Physics
