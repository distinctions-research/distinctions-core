module

public import Distinctions.Observer.WriterOmission

@[expose] public section

/-!
# Why a repeated writer must contain all four phases

Use the two negative projectors after transporting the forbidden
space into legal coordinates. The kernels meet in dimension at least
eight. The kernel of the first projector meets the range of the
second in dimension at least four. A writer exchanging the two
halves therefore has four compulsory eigenvalues.
-/

noncomputable section
namespace Distinctions.Observer.WriterOmission

open Matrix Finset Module Transfer PartnerChange
open scoped Matrix


variable {E D : Op}

abbrev State := Window → ℂ
abbrev Writer := (State × State) →ₗ[ℂ] (State × State)

def plus (E D : Op) := LinearMap.ker E.mulVecLin ⊓ LinearMap.ker D.mulVecLin

def minus (E D : Op) := LinearMap.ker E.mulVecLin ⊓ LinearMap.range D.mulVecLin

theorem kernel_size (U : Op) : finrank ℂ (LinearMap.ker U.mulVecLin) + U.rank = 16 := by
  rw [Nat.add_comm,Matrix.rank,U.mulVecLin.finrank_range_add_finrank_ker,Module.finrank_pi]
  exact Fintype.card_fin _

theorem intersections (re : E.rank = 2) (rd : D.rank = 6) :
    8 ≤ finrank ℂ (plus E D) ∧ 4 ≤ finrank ℂ (minus E D) := by
  have he := kernel_size E
  have hd := kernel_size D
  have join (T : Submodule ℂ State) :
      finrank ℂ (LinearMap.ker E.mulVecLin) + finrank ℂ T ≤
        16 + finrank ℂ (LinearMap.ker E.mulVecLin ⊓ T : Submodule ℂ State) := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq]
    apply Nat.add_le_add_right
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_pi]
    exact (Fintype.card_fin _).le
  obtain ⟨ha,hb⟩ := And.intro (join (LinearMap.ker D.mulVecLin)) (join (LinearMap.range D.mulVecLin))
  change finrank ℂ (LinearMap.ker E.mulVecLin) + finrank ℂ (LinearMap.ker D.mulVecLin) ≤
    16 + finrank ℂ (plus E D) at ha
  change finrank ℂ (LinearMap.ker E.mulVecLin) + D.rank ≤ 16 + finrank ℂ (minus E D) at hb
  constructor <;> omega

theorem positive {x : State} (hx : x ∈ plus E D) :
    (reflect E * reflect D) *ᵥ x = x := by
  have he : E *ᵥ x = 0 := hx.1
  have hd : D *ᵥ x = 0 := hx.2
  simp only [reflect,← mulVec_mulVec,sub_mulVec,one_mulVec,add_mulVec,he,hd,add_zero,sub_zero]

theorem negative {x : State} (hd : Sharp D) (hx : x ∈ minus E D) :
    (reflect E * reflect D) *ᵥ x = -x := by
  have he : E *ᵥ x = 0 := hx.1
  have hr : D *ᵥ x = x := by
    obtain ⟨y,hy⟩ := hx.2
    rw [← hy,Matrix.mulVecLin_apply,mulVec_mulVec,hd.twice]
  have hh : reflect D *ᵥ x = -x := by
    rw [reflect,sub_mulVec,one_mulVec,add_mulVec,hr]
    abel
  rw [← mulVec_mulVec,hh,mulVec_neg,reflect,sub_mulVec,one_mulVec,add_mulVec,he,add_zero,sub_zero]

def hasPhase (K : Writer) (z : ℂ) : Prop :=
  ∃ w : State × State, w ≠ 0 ∧ K w = z • w

theorem lift_phase (K : Writer) (hk : ∀ x, (K (x,0)).1 = 0)
    {z : ℂ} (hz : z ≠ 0) {x : State} (hx : x ≠ 0) (h : K (K (x,0)) = (z^2) • (x,0)) :
    hasPhase K z := by
  refine ⟨K (x,0) + z • (x,0),?_,?_⟩
  · intro he
    have h0 : (K (x,0)).1 + z • x = 0 := congrArg Prod.fst he
    rw [hk,zero_add] at h0
    exact (smul_ne_zero hz hx) h0
  · rw [map_add,map_smul,h,sq,MulAction.mul_smul,smul_add,add_comm]

theorem phases (K : Writer) (hk : ∀ x, (K (x,0)).1 = 0)
    (hs : ∀ x, K (K (x,0)) = ((reflect E * reflect D) *ᵥ x,0))
    (hd : Sharp D) (re : E.rank = 2) (rd : D.rank = 6) :
    hasPhase K 1 ∧ hasPhase K (-1) ∧ hasPhase K Complex.I ∧ hasPhase K (-Complex.I) := by
  obtain ⟨h₁,h₂⟩ := intersections re rd
  obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank ℂ (plus E D) from lt_of_lt_of_le (by decide) h₁)
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank ℂ (minus E D) from lt_of_lt_of_le (by decide) h₂)
  have u0 : u.val ≠ 0 := fun h => hu (Subtype.ext h)
  have v0 : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  refine ⟨lift_phase K hk one_ne_zero u0 ?_,lift_phase K hk (neg_ne_zero.mpr one_ne_zero) u0 ?_,
    lift_phase K hk Complex.I_ne_zero v0 ?_,lift_phase K hk (neg_ne_zero.mpr Complex.I_ne_zero) v0 ?_⟩
  · rw [hs,positive u.property,one_pow,one_smul]
  · rw [hs,positive u.property,neg_sq,one_pow,one_smul]
  · rw [hs,negative hd v.property,Complex.I_sq,neg_one_smul]
    simp
  · rw [hs,negative hd v.property,neg_sq,Complex.I_sq,neg_one_smul]
    simp

end Distinctions.Observer.WriterOmission
