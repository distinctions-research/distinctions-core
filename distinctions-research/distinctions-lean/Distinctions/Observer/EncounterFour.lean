module

public import Distinctions.Observer.EncounterPhase
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A four-turn return forces agreement on the returning vector

The imaginary part of a two-turn overlap is the squared distance
between the two projections. Split a four-turn return in half.
The two imaginary parts have opposite signs, so both must vanish.
-/

noncomputable section
namespace Distinctions.Observer.Encounter
open Module Submodule Complex
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

abbrev turn (K : Submodule ℂ E) := phase I K

theorem self (K : Submodule ℂ E) (x y : E) :
    ⟪proj K x,y⟫_ℂ = ⟪x,proj K y⟫_ℂ :=
  K.inner_orthogonalProjection_left_eq_right x y

theorem in_space (K : Submodule ℂ E) (x : E) : proj K x ∈ K :=
  (K.orthogonalProjection x).property

theorem proj_of_mem {K : Submodule ℂ E} {x : E} (h : x ∈ K) : proj K x = x :=
  orthogonalProjection_eq_self_iff.mpr h

theorem expand (K : Submodule ℂ E) (x : E) :
    turn K x = x + (I-1) • proj K x := by
  have eq : proj Kᗮ x = x - proj K x := orthogonalProjection_orthogonal_val x
  rw [turn,eval,eq,sub_smul,one_smul]
  abel

theorem ready_iff (K : Submodule ℂ E) (x : E) : turn K x = I • x ↔ x ∈ K := by
  rw [expand]
  have e : x + (I-1) • x = I • x := by rw [sub_smul,one_smul]; abel
  constructor
  · intro h
    have ne : I-1 ≠ 0 := by
      intro hz
      have := congrArg Complex.im hz
      simp at this
    have hh := smul_right_injective E ne (add_left_cancel (h.trans e.symm))
    exact hh ▸ in_space K x
  · intro h
    rw [proj_of_mem h,e]

theorem ip_self (K : Submodule ℂ E) (x : E) :
    ⟪x,proj K x⟫_ℂ = (‖proj K x‖:ℂ)^2 := by
  rw [← proj_of_mem (in_space K x), ← self K x,inner_self_eq_norm_sq_to_K,proj_of_mem (in_space K x)]
  rfl

theorem overlap (A B : Submodule ℂ E) (x : E) :
    (⟪x,turn B (turn A x)⟫_ℂ).im = ‖proj B x - proj A x‖^2 := by
  have ex : ⟪x,x⟫_ℂ = (‖x‖:ℂ)^2 := inner_self_eq_norm_sq_to_K x
  rw [expand B,inner_add_right,inner_smul_right,← self B x,expand A,
    inner_add_right,inner_smul_right,inner_add_right,inner_smul_right,
    self B x x,ip_self,ip_self,ex,norm_sub_sq (𝕜 := ℂ)]
  simp only [sq,Complex.add_re,Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,Complex.sub_re,Complex.sub_im,I_re,I_im,Complex.one_im,
    Complex.one_re,RCLike.re_to_complex]
  ring

theorem reflect_pair {A B : Submodule ℂ E} {x : E} (he : proj A x = proj B x) :
    turn B (turn A x) = x - (2:ℂ) • proj A x := by
  rw [expand B,expand A,map_add,map_smul,he,proj_of_mem (in_space B x)]
  have e : I-1 + (I-1)*(1+(I-1)) = -(2:ℂ) := by
    linear_combination Complex.I_sq
  rw [sub_eq_add_neg x ((2:ℂ) • proj B x),← neg_smul,← e]
  module

theorem four_return (A B C D : Submodule ℂ E) (x : E)
    (h : turn D (turn C (turn B (turn A x))) = x) :
    proj A x = proj B x ∧ proj A x = proj C x ∧ proj A x = proj D x := by
  let g : E →ₗᵢ[ℂ] E := {
    toLinearMap := turn D ∘ₗ turn C
    norm_map' := fun y => by
      change ‖phase I D (phase I C y)‖ = _
      rw [phase_norm norm_I,phase_norm norm_I] }
  have e : ⟪turn D (turn C x),x⟫_ℂ = ⟪x,turn B (turn A x)⟫_ℂ := by
    have he := g.inner_map_map x (turn B (turn A x))
    change g (turn B (turn A x)) = x at h
    rw [h] at he
    exact he
  rw [← inner_conj_symm] at e
  have eq := congrArg Complex.im e
  rw [Complex.conj_im,overlap,overlap] at eq
  have ab : proj A x = proj B x := by
    have : ‖proj B x - proj A x‖^2 = 0 := by nlinarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this))).symm
  have cd : proj C x = proj D x := by
    rw [ab,sub_self,norm_zero] at eq
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith :
      ‖proj D x - proj C x‖^2 = 0)))).symm
  have inv : turn D (turn C (turn D (turn C x))) = x := by
    have ha := (ready_iff C _).mpr (in_space C x)
    have hb := (ready_iff D _).mpr (show proj C x ∈ D by rw [cd]; exact in_space D x)
    rw [reflect_pair cd,map_sub,map_smul,ha,map_sub,map_smul,map_smul,hb,
      reflect_pair cd,smul_smul I I,I_mul_I,neg_one_smul,smul_neg]
    abel
  have ac : turn B (turn A x) = turn D (turn C x) := g.injective (h.trans inv.symm)
  rw [reflect_pair ab,reflect_pair cd] at ac
  have same := smul_right_injective E (by norm_num : (2:ℂ) ≠ 0) (sub_right_inj.mp ac)
  exact ⟨ab,same,same.trans cd⟩

end Distinctions.Observer.Encounter
