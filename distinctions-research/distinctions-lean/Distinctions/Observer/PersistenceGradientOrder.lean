module

public import Distinctions.Observer.PersistenceGradient

@[expose] public section

/-!
# How much can two adjacent exchanges disagree?

The forward path and the reversed spin order have the same position
endpoint. In a state with positive partial transpose their squared
disagreement costs at most sixteen times the one-step energy.
-/

noncomputable section
namespace Distinctions.Observer.PersistenceGradient

open Matrix Equiv SeparatedRead FiniteMatrixQuantum
open scoped ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def mismatch (p : Perm J) (S : J → Perm I) : Joint I J :=
  move (p.trans p) (twice p S) - move (p.trans p) (fun x => (twice p S x).symm)

/-- The position permutations cancel from the output being compared. -/
theorem mismatch_apply (p : Perm J) (S : J → Perm I) (hs : ∀ x, (S x).symm = S x)
    (v : I × J → ℂ) (i : I) (x : J) :
    (mismatch p S *ᵥ v) (i,x) =
    v (S (p x) (S x i),p (p x)) - v (S x (S (p x) i),p (p x)) := by
  simp [mismatch,move,mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib,ite_mul,twice,hs]

private theorem parallel {T : Type} [Fintype T] [DecidableEq T]
    (U V : Op T) (hu : Uᴴ*U = 1) (hv : Vᴴ*V = 1) :
    ((2:ℝ) • (energy U + energy V) - (U-V)ᴴ*(U-V)).PosSemidef := by
  convert posSemidef_conjTranspose_mul_self ((1-U)+(1-V)) using 1
  simp only [energy,conjTranspose_add,conjTranspose_sub,conjTranspose_one,add_mul,mul_add,
    sub_mul,mul_sub,one_mul,mul_one,hu,hv]
  module

theorem disagreement {ρ : Joint I J} (h : Density ρ) (hp : (pt ρ).PosSemidef)
    (p : Perm J) (S : J → Perm I) (hs : ∀ x, (S x).symm = S x) :
    mean ρ ((mismatch p S)ᴴ * mismatch p S) ≤ 16 * mean ρ (first p S) := by
  have hd := h.nonneg (budget p S)
  rw [mean_sub,mean_smul] at hd
  have hu := h.nonneg (parallel _ _ (unitary (p.trans p) (twice p S)).2
    (unitary (p.trans p) fun x => (twice p S x).symm).2)
  rw [mean_sub,mean_smul,mean_add] at hu
  change 0 ≤ 2 * (mean ρ (direct p S) + mean ρ (reverse p S)) -
    mean ρ ((mismatch p S)ᴴ * mismatch p S) at hu
  linarith [ppt h hp p S hs]

end Distinctions.Observer.PersistenceGradient
