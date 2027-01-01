module

public import Distinctions.Observer.EncounterPartnerBound

@[expose] public section

/-!
# The Cartesian crossed contraction

The first pair of indices labels physical triplets. The second
labels the two angular indices. A fresh input factors against
the scalar. A return pairs each triplet with its own index.
-/

noncomputable section
namespace Distinctions.Observer.EncounterPartner
open scoped InnerProductSpace ComplexConjugate

abbrev PairIndex := Fin 3 × Fin 3
abbrev Register := EuclideanSpace ℂ PairIndex
abbrev Four := EuclideanSpace ℂ (PairIndex × PairIndex)

def scalar : Register :=
  fun i => if i.1 = i.2 then (↑(Real.sqrt (1/3)) : ℂ) else 0

def distributed : Four := fun ij => if ij.1 = ij.2 then 1/3 else 0

theorem scalar_unit : ‖scalar‖ = 1 := by
  have hh : ‖scalar‖^2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
    have hm : ‖(↑(Real.sqrt (1/3)) : ℂ)‖^2 = 1/3 := by
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num)]
    norm_num [scalar,apply_ite norm,ite_pow,hm]
  nlinarith [norm_nonneg scalar]

theorem distributed_unit : ‖distributed‖ = 1 := by
  have hh : ‖distributed‖^2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
    norm_num [distributed,apply_ite norm,ite_pow,norm_div,PairIndex]
  nlinarith [norm_nonneg distributed]

def fresh : Register →ₗᵢ[ℂ] Four where
  toFun x := fun ij => x ij.1 * scalar ij.2
  map_add' x y := by ext i; simp [add_mul]
  map_smul' r x := by ext i; simp [mul_assoc]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
    change (∑ i : PairIndex, ∑ j : PairIndex, ‖x i * scalar j‖^2) = _
    simp only [norm_mul,mul_pow,← Finset.mul_sum]
    have hs : (∑ j : PairIndex, ‖scalar j‖^2) = 1 := by
      rw [← PiLp.norm_sq_eq_of_L2 _ scalar,scalar_unit,one_pow]
    simp only [hs,mul_one]
    exact (PiLp.norm_sq_eq_of_L2 _ x).symm

theorem cartesian : Promises fresh scalar distributed := by
  refine ⟨scalar_unit,distributed_unit,?_⟩
  intro x
  rw [PiLp.inner_apply,Fintype.sum_prod_type,PiLp.inner_apply,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hs : conj (scalar i) = scalar i := by simp [scalar,apply_ite conj]
  have hf (j : PairIndex) : fresh x (i,j) = x i * scalar j := rfl
  simp [RCLike.inner_apply,distributed,hf,ite_mul,hs]
  ring

end Distinctions.Observer.EncounterPartner
