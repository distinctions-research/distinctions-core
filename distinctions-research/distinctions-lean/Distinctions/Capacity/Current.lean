module

public import Distinctions.Capacity.Reconstruction
public import Distinctions.Core.FiniteProbInfo
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Currents, conductances and conservation

We work with masses, so the continuous linear operator below acts as
right multiplication by a generator on row vectors. The input T supplies
only the off-diagonal entries. Its diagonal cancels from every current.
None of the algebraic identities here requires a sign condition on T.
-/
noncomputable section
namespace Distinctions.Capacity
open Finset FiniteProbInfo

variable {ι : Type*} [Fintype ι] {T : ι → ι → ℝ} {μ : ι → ℝ}

/-- Outgoing minus incoming flux at the edge (i,j). -/
def current (T : ι → ι → ℝ) (p : ι → ℝ) (i j : ι) := p i * T i j - p j * T j i

omit [Fintype ι] in
theorem current_swap (T : ι → ι → ℝ) (p : ι → ℝ) (i j : ι) :
    current T p j i = -current T p i j := (neg_sub ..).symm

/-- Forward equation for masses. -/
def generator (T : ι → ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p i => ∑ j, (p j * T j i - p i * T i j)
      map_add' := by
        intro p q
        ext i
        simp only [Pi.add_apply,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      map_smul' := by
        intro r p
        ext i
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
        exact sum_congr rfl fun _ _ => by ring }

theorem generator_apply (T : ι → ι → ℝ) (p : ι → ℝ) (i : ι) :
    generator T p i = ∑ j, current T p j i := rfl

theorem generator_total (T : ι → ι → ℝ) (p : ι → ℝ) :
    ∑ i, generator T p i = 0 := by
  simp only [generator_apply,current,sum_sub_distrib]
  exact sub_eq_zero.mpr (sum_comm)

theorem generator_pairing (T : ι → ι → ℝ) (p v : ι → ℝ) :
    -(∑ i, generator T p i * v i) =
      (∑ i, ∑ j, current T p i j * (v i - v j)) / 2 := by
  let a := ∑ i, ∑ j, current T p j i * v i
  have h : (∑ i, ∑ j, current T p i j * v i) = -a := by
    unfold a
    simp only [← sum_neg_distrib,← neg_mul,← current_swap]
  have k : (∑ i, ∑ j, current T p i j * v j) = a := sum_comm
  simp only [generator_apply,sum_mul,mul_sub,sum_sub_distrib]
  rw [h,k]
  change -a = _
  ring

omit [Fintype ι] in
theorem Balanced.current_eq (h : Balanced T μ) (p : ι → ℝ) (i j : ι) :
    current T p i j = μ i * T i j * (p i / μ i - p j / μ j) := by
  rw [mul_sub,h.balance i j]
  nth_rw 1 [← h.balance i j]
  unfold current
  field_simp [(h.pos i).ne',(h.pos j).ne']
  ring

theorem Balanced.stationary (h : Balanced T μ) : generator T μ = 0 := by
  ext i
  rw [generator_apply]
  exact sum_eq_zero fun j _ => sub_eq_zero.mpr (h.balance j i)

section Normalization
variable [Nonempty ι] {ν : ι → ℝ}

theorem Positive.total (h : Positive μ) : 0 < ∑ i, μ i :=
  sum_pos (fun i _ => h i) univ_nonempty

/-- Fix the unknown scale by requiring total mass one. -/
def Positive.law (h : Positive μ) : Law ι where
  mass i := (∑ j, μ j)⁻¹ * μ i
  nonneg i := (mul_pos (inv_pos.mpr h.total) (h i)).le
  total := by rw [← mul_sum,inv_mul_cancel₀ h.total.ne']

theorem Positive.law_pos (h : Positive μ) : Positive h.law.mass :=
  fun i => mul_pos (inv_pos.mpr h.total) (h i)

theorem Balanced.normalized (h : Balanced T μ) : Balanced T h.pos.law.mass :=
  h.scale (inv_pos.mpr h.pos.total)

theorem Positive.law_eq_iff (h : Positive μ) (k : Positive ν) :
    h.law = k.law ↔ ∃ c : ℝ, 0 < c ∧ ∀ i, ν i = c * μ i := by
  constructor
  · intro e
    refine ⟨(∑ j, ν j) * (∑ j, μ j)⁻¹,mul_pos k.total (inv_pos.mpr h.total),fun i => ?_⟩
    have ea : h.law.mass i = k.law.mass i := congrArg (fun L : Law ι => L.mass i) e
    rw [mul_assoc]
    change ν i = (∑ j, ν j) * h.law.mass i
    rw [ea]
    exact (mul_inv_cancel_left₀ k.total.ne' (ν i)).symm
  · rintro ⟨c,hc,eq⟩
    apply Law.ext
    funext i
    simp only [law,eq,← mul_sum]
    rw [mul_inv_rev, mul_assoc,inv_mul_cancel_left₀ hc.ne']

end Normalization
end Distinctions.Capacity
