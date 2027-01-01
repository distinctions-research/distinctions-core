module

public import Distinctions.Observer.FormationRead
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# The most frequent conclusive exclusion by separated readers

Both labs resolve their own two spins into 00, 11 and the symmetric
and antisymmetric combinations of 01 and 10. They compare one classical
label each. Equal labels exclude the single-parent history. Unequal
labels keep every single-parent event and reach the posterior ceiling.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange.Comparison

open Matrix SeparatedRead
open scoped ComplexOrder Kronecker

/-- Use unnormalized kets. Only the two mixed labels have weight two. -/
def ket (p i : Arm) : ℂ :=
  if p.1 = p.2 then (if i = p then 1 else 0)
  else if i.1 = i.2 then 0 else if p.1 && i.1 then -1 else 1

def weight (p : Arm) : ℂ := if p.1 = p.2 then 1 else (2:ℂ)⁻¹

def bit (p : Arm) : Local Arm := Matrix.of fun i j => weight p * ket p i * ket p j

theorem flip (p i j : Arm) : ket p i.swap * ket p j.swap = ket p i * ket p j := by
  have phase (a : Arm) : ket p a.swap = (if p = (true,false) then -1 else 1) * ket p a := by
    rcases p with ⟨_|_,_|_⟩ <;> rcases a with ⟨_|_,_|_⟩ <;> norm_num [ket]
  rw [phase,phase]
  split <;> ring

theorem unit (p : Arm) : ∑ i, weight p * ket p i * ket p i = 1 := by
  rcases p with ⟨_|_,_|_⟩ <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,weight,ket]

theorem complete : ∑ p, bit p = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [Matrix.sum_apply,Fintype.sum_prod_type,Fintype.sum_bool,weight,ket,
      bit,Matrix.one_apply]

theorem idempotent (p : Arm) : bit p * bit p = bit p := by
  ext i j
  rw [mul_apply]
  conv_rhs => rw [← one_mul (bit p i j),← unit p, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by simp only [bit,of_apply]; ring)

theorem self (p : Arm) : (bit p)ᴴ = bit p := by
  have wk : star (weight p) = weight p := by simp [weight,apply_ite]
  have vk (i) : star (ket p i) = ket p i := by unfold ket; split_ifs <;> simp
  ext i j
  simp only [conjTranspose_apply,bit,of_apply,StarMul.star_mul,wk,vk]
  ring

theorem valid (p : Arm) : (bit p).PosSemidef ∧ (1 - bit p).PosSemidef := by
  constructor
  · simpa only [self,idempotent] using posSemidef_conjTranspose_mul_self (bit p)
  · have h := posSemidef_conjTranspose_mul_self (1 - bit p)
    rw [Matrix.conjTranspose_sub,conjTranspose_one,self,Matrix.sub_mul,one_mul,
      Matrix.mul_sub,mul_one,idempotent,sub_self,sub_zero] at h
    exact h

def same : Op := ∑ p, bit p ⊗ₖ bit p

def different : Op := 1 - same

theorem outcomes : Separated same ∧ Separated different := by
  refine ⟨Separated.branches _ fun p => .leaf (valid p).1 (valid p).1,?_⟩
  have h : different = ∑ p, bit p ⊗ₖ (1 - bit p) := by
    simp only [Physics.tensor_sub_right,Finset.sum_sub_distrib]
    have hu : (∑ p, bit p ⊗ₖ (1 : Local Arm)) = (∑ p, bit p) ⊗ₖ (1 : Local Arm) := by
      ext i j
      simp [Matrix.sum_apply,Finset.sum_mul]
    rw [hu,complete,one_kronecker_one]
    rfl
  rw [h]
  exact Separated.branches _ fun p => .leaf (valid p).1 (valid p).2

theorem same_trace : same.trace = 4 := by
  have ht (p) : (bit p).trace = 1 := unit p
  simp [same,trace_sum,trace_kronecker,ht,Arm]

theorem excludes : F * same = 0 := by
  rw [same,Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro p _
  let C := bit p ⊗ₖ bit p
  have h : W * C = C := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [W,left]
    change bit p j k * bit p i l = bit p i k * bit p j l
    simp only [bit,of_apply]
    ring
  have u : A * B * C = C := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [A,B,Matrix.mul_assoc,left,left]
    change bit p i.swap k * bit p j.swap l = bit p i k * bit p j l
    simp only [bit,of_apply]
    linear_combination (weight p ^ 2 * ket p k * ket p l) * flip p i j
  change F * C = 0
  rw [paired,Matrix.sub_mul,Matrix.smul_mul,one_mul,Matrix.smul_mul,add_mul,
    Matrix.mul_assoc,h,u]
  module

end Distinctions.Observer.FormationExchange.Comparison
