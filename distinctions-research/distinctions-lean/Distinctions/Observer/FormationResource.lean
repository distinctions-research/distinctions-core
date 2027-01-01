module

public import Distinctions.Observer.FormationRead

@[expose] public section

/-!
# Adding a maximally entangled pair to the two labs

The two resource labels are adjacent to their local spins. After the
partial transpose the two ancillary labels cross. Distinct labels then
give orthogonal copies of the same test vector.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange.ResourcePair

open Matrix SeparatedRead Finset
open scoped ComplexOrder

abbrev Labs (K : Type) := (Arm × K) × (Arm × K)
abbrev Test (K : Type) := Matrix (Labs K) (Labs K) ℂ

variable {K : Type} [Fintype K] [DecidableEq K]

def atPair (a b : K) (i : Index) : Labs K := ((i.1,a),(i.2,b))

def copy (a b : K) : Matrix (Labs K) Index ℂ :=
  Matrix.of fun x i => if x = atPair a b i then 1 else 0

theorem rows (a b : K) (T : Test K) (i : Index) (j : Labs K) :
    ((copy a b)ᴴ * T) i j = T (atPair a b i) j := by
  simp [copy,mul_apply,apply_ite (starRingEnd ℂ),ite_mul]

theorem entries (a b c d : K) (T : Test K) (i j : Index) :
    ((copy a b)ᴴ * T * copy c d) i j = T (atPair a b i) (atPair c d j) := by
  rw [mul_apply]
  simp only [rows]
  simp [copy,mul_ite]

theorem gram (a b c d : K) :
    (copy a b)ᴴ * copy c d = if a = c ∧ b = d then 1 else 0 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have h := entries a b c d 1 (i,j) (k,l)
  rw [Matrix.mul_one] at h
  rw [h]
  simp [atPair,Matrix.one_apply,ite_apply]
  split_ifs <;> simp_all [Matrix.one_apply]

def insert (K : Type) [Fintype K] [DecidableEq K] : Matrix (Labs K) Index ℂ :=
  ∑ a, copy a a

def block (T : Test K) : Op := (insert K)ᴴ * T * insert K

theorem contract (T : Test K) :
    block T = ∑ a, ∑ b, (copy a a)ᴴ * T * copy b b := by
  simp only [block,insert,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum]
  exact Finset.sum_comm

theorem unit : block (1 : Test K) = (Fintype.card K : ℂ) • (1 : Op) := by
  rw [contract]
  ext i j
  simp [gram,Matrix.sum_apply,Matrix.one_apply]

theorem crossing (T : Test K) :
    pt (block T) = ∑ a, ∑ b, (copy a b)ᴴ * pt T * copy b a := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change block T (i,l) (k,j) = _
  rw [contract]
  simp only [Matrix.sum_apply,entries]
  rfl

theorem lift_form (a b c d : K) (T : Test K) (v : Index → ℂ) :
    star (copy a b *ᵥ v) ⬝ᵥ (T *ᵥ (copy c d *ᵥ v)) =
      star v ⬝ᵥ (((copy a b)ᴴ * T * copy c d) *ᵥ v) := by
  simp only [star_mulVec,dotProduct_mulVec,vecMul_vecMul]

theorem copies (a b c d : K) (v : Index → ℂ) :
    star (copy a b *ᵥ v) ⬝ᵥ (copy c d *ᵥ v) =
      if a = c ∧ b = d then star v ⬝ᵥ v else 0 := by
  have h := lift_form a b c d 1 v
  rw [one_mulVec,Matrix.mul_one,gram] at h
  split_ifs at h ⊢ <;> simpa using h

end Distinctions.Observer.FormationExchange.ResourcePair
