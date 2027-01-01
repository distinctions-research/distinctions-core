module

public import Distinctions.Observer.FirstService

@[expose] public section

/-!
# Reset coordinates from the signed pulse count

The first bit stays in its original basis. On the second bit the
coordinate map is the inverse rotation through the spinor angle.
Composition therefore depends only on the difference of the phases.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows

open Matrix FirstCorner FirstPacking Real
open scoped Kronecker

def spin (t : ℝ) : Mat := Matrix.of fun b c =>
  if b = c then (cos t : ℂ) else if b then (sin t : ℂ) else -(sin t : ℂ)

theorem spin_add (t s : ℝ) : spin (t+s) = spin t * spin s := by
  ext i j
  cases i <;> cases j <;>
    simp [spin,mul_apply,Fintype.sum_bool,cos_add,sin_add] <;> ring

theorem spin_adjoint (t : ℝ) : (spin t)ᴴ = spin (-t) := by
  ext i j
  cases i <;> cases j <;>
    simp only [spin,conjTranspose_apply,of_apply,Bool.true_eq_false,Bool.false_eq_true,
      ite_false,ite_true,cos_neg,sin_neg,Complex.ofReal_neg,map_neg,neg_neg,
      Complex.star_def,Complex.conj_ofReal]

theorem spin_zero : spin 0 = 1 := by
  ext i j
  cases i <;> cases j <;> simp [spin,one_apply]

def axes (N i : ℕ) : Box := (1 : Mat) ⊗ₖ spin (-(π * phase N i))

theorem axes_unit (N i : ℕ) : (axes N i)ᴴ * axes N i = 1 := by
  have h (R M : Mat) : (R ⊗ₖ M)ᴴ = Rᴴ ⊗ₖ Mᴴ := by
    ext i j
    simp [mul_comm]
  rw [axes,h,← mul_kronecker_mul,conjTranspose_one,Matrix.one_mul,spin_adjoint,
    ← spin_add,neg_add_cancel,spin_zero,one_kronecker_one]

theorem change_eq (P : Mat) (U : Write) :
    change P U = ((1 : Mat) ⊗ₖ P) * U := by
  ext ⟨a,b⟩ i
  simp [change,mul_apply,Fintype.sum_prod_type,one_apply,ite_mul]

theorem axes_change (N i j : ℕ) (U : Write) :
    axes N i * U = change (rot N i j) (axes N j * U) := by
  have hr : rot N i j = spin (π * (phase N j - phase N i)) := rfl
  rw [change_eq,hr,axes,axes,← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,
    ← spin_add,show π * (phase N j - phase N i) + -(π * phase N j) = -(π * phase N i) by ring]

theorem axes_fixed (N i : ℕ) (k : Bool) : A k * axes N i = axes N i * A k := by
  let R : Mat := Matrix.of fun a b => if a = false ∧ b = k then 1 else 0
  have ha : A k = R ⊗ₖ (1 : Mat) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [A,R,one_apply,ite_mul]
    split_ifs <;> simp_all
  rw [axes,ha,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,
    Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]

end Distinctions.Observer.FirstRows
