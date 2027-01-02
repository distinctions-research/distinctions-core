module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# A negative control for the spectator interface

Transpose preserves the density matrices of a whole finite system. There
is no additive positive extension of single-qubit transpose with an idle
second qubit, even if the product rule is imposed only on densities.
The test uses six pure product preparations and a Bell state.
-/

@[expose] public section
noncomputable section
namespace SpectatorTest
open Matrix
open scoped ComplexOrder Kronecker
abbrev Q := Matrix Bool Bool ℂ
abbrev Two := Matrix (Bool × Bool) (Bool × Bool) ℂ

def Density {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) := A.PosSemidef ∧ trace A = 1

theorem whole {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ} (h : Density A) :
    Density Aᵀ ∧ Aᵀᵀ = A :=
  ⟨⟨h.1.transpose, (trace_transpose A).trans h.2⟩, transpose_transpose A⟩

def pureHalf {ι : Type} (v : ι → ℂ) := (1/2 : ℝ) • vecMulVec v (star v)
def eqState (s : ℂ) : Q := pureHalf (fun i : Bool => if i then s else 1)
def pole (b : Bool) : Q :=
  let v : Bool → ℂ := fun i => if i = b then 1 else 0
  vecMulVec v (star v)
def bell : Two := pureHalf fun i => if i.1 = i.2 then 1 else 0

theorem eq_density (s : ℂ) (h : s * star s = 1) : Density (eqState s) := by
  rw [Complex.star_def] at h
  refine ⟨(posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/2), ?_⟩
  norm_num [vecMulVec_apply, eqState, pureHalf, trace, Fintype.sum_bool, h, Complex.real_smul]

theorem pole_density (b : Bool) : Density (pole b) := by
  refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
  cases b <;> norm_num [vecMulVec_apply, pole, trace, Fintype.sum_bool]

theorem bell_density : Density bell := by
  refine ⟨(posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/2), ?_⟩
  norm_num [vecMulVec_apply, bell, pureHalf, trace, Fintype.sum_prod_type, Fintype.sum_bool, Complex.real_smul]

set_option maxHeartbeats 1200000 in
theorem six_inputs :
    bell + bell + pole false ⊗ₖ pole true + pole true ⊗ₖ pole false =
    eqState 1 ⊗ₖ eqState 1 + eqState (-1) ⊗ₖ eqState (-1) +
    eqState Complex.I ⊗ₖ eqState (-Complex.I) +
    eqState (-Complex.I) ⊗ₖ eqState Complex.I := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [vecMulVec_apply, bell, eqState, pureHalf, pole, Complex.real_smul, Complex.star_def,
      kronecker_apply, Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq]

def score (A : Two) : ℂ :=
  A (false,true) (false,true) + A (true,false) (true,false) -
  A (false,true) (true,false) - A (true,false) (false,true)

theorem score_add (A B : Two) : score (A+B) = score A + score B := by
  simp only [score, Matrix.add_apply]
  ring

theorem score_nonneg {A : Two} (h : A.PosSemidef) : 0 ≤ score A := by
  let x : Bool × Bool → ℂ := fun i =>
    if i.1 then (if i.2 then 0 else -1) else if i.2 then 1 else 0
  have e : score A = star x ⬝ᵥ A *ᵥ x := by
    norm_num [score, dotProduct, mulVec, x, Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  rw [e]
  exact h.dotProduct_mulVec_nonneg _

theorem no_positive_lift (T : Two → Two) (ha : ∀ x y, T (x+y) = T x + T y)
    (ht : ∀ x y : Q, Density x → Density y → T (x ⊗ₖ y) = xᵀ ⊗ₖ y)
    (hp : ∀ x, Density x → (T x).PosSemidef) : False := by
  have h := congrArg (fun x => score (T x)) six_inputs
  have h₁ := eq_density 1 (by simp)
  have h₂ := eq_density (-1) (by simp)
  have h₃ := eq_density Complex.I (by simp)
  have h₄ := eq_density (-Complex.I) (by simp)
  simp only [ha, score_add, ht _ _ h₁ h₁, ht _ _ h₂ h₂, ht _ _ h₃ h₄, ht _ _ h₄ h₃,
    ht _ _ (pole_density false) (pole_density true), ht _ _ (pole_density true) (pole_density false)] at h
  have hs := (Complex.nonneg_iff.mp (score_nonneg (hp bell bell_density))).1
  generalize score (T bell) = z at h hs
  norm_num [score, kronecker_apply, eqState, pole, pureHalf, vecMulVec_apply,
    Complex.star_def, Complex.real_smul] at h
  have hr := congrArg Complex.re h
  norm_num at hr
  linarith

end SpectatorTest
