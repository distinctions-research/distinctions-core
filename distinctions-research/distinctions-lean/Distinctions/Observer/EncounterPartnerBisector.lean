module

public import Distinctions.Observer.EncounterPartnerStation

@[expose] public section

/-!
# Rotating the one scalar line

Keep every fresh component orthogonal to o. Replace A o by
the unit bisector of A o and b. This gives an isometric
inclusion of the successful output rows.
-/

noncomputable section
namespace Distinctions.Observer.EncounterPartner
open scoped InnerProductSpace ComplexConjugate

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {A : X →ₗᵢ[ℂ] E} {o : X} {b : E}

def coeff : ℂ := ↑(Real.sqrt (3/8))
def amplitude : ℂ := coeff * 4 / 3
def bisector (A : X →ₗᵢ[ℂ] E) (o : X) (b : E) : E := coeff • (A o+b)

theorem coeff_sq : ‖coeff‖^2 = 3/8 := by
  rw [coeff,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num)]

theorem amplitude_sq : ‖amplitude‖^2 = 2/3 := by
  rw [amplitude,norm_div,norm_mul,div_pow,mul_pow,coeff_sq]
  norm_num

theorem unit_bisector (h : Promises A o b) : ‖bisector A o b‖ = 1 := by
  have hh : ‖bisector A o b‖^2 = 1 := by
    rw [bisector,norm_smul,mul_pow,coeff_sq,norm_add_sq (𝕜 := ℂ),
      A.norm_map,h.returned,h.gram,inner_self_eq_norm_sq_to_K,h.initial]
    norm_num [RCLike.re_to_complex,div_eq_mul_inv,Complex.inv_re,Complex.normSq_apply]
  nlinarith [norm_nonneg (bisector A o b)]

def rest (o x : X) := x - ⟪o,x⟫_ℂ • o

theorem unit_inner (ho : ‖o‖ = 1) : ⟪o,o⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,ho]
  simp

theorem orthogonal (ho : ‖o‖ = 1) (x : X) : ⟪rest o x,o⟫_ℂ = 0 := by
  rw [rest,inner_sub_left,inner_smul_left,unit_inner ho,inner_conj_symm,mul_one,sub_self]

theorem split_sq {x y : X} (h : ⟪x,y⟫_ℂ = 0) (hy : ‖y‖ = 1) (r : ℂ) :
    ‖x+r • y‖^2 = ‖x‖^2+‖r‖^2 := by
  rw [norm_add_sq (𝕜 := ℂ),inner_smul_right,h,norm_smul,hy]
  simp

theorem decompose (ho : ‖o‖ = 1) (x : X) : ‖x‖^2 = ‖rest o x‖^2+‖⟪o,x⟫_ℂ‖^2 := by
  rw [← split_sq (orthogonal ho x) ho,rest,sub_add_cancel]

def rows (h : Promises A o b) : X →ₗᵢ[ℂ] E where
  toFun x := A (rest o x) + ⟪o,x⟫_ℂ • bisector A o b
  map_add' x y := by
    simp only [rest,map_sub,map_add,inner_add_right,add_smul]
    abel
  map_smul' r x := by
    simp only [rest,inner_smul_right,← smul_smul,← smul_sub,map_smul,
      RingHom.id_apply,smul_add]
  norm_map' x := by
    have hh : ⟪A (rest o x),bisector A o b⟫_ℂ = 0 := by
      rw [bisector,inner_smul_right,inner_add_right,A.inner_map_map,h.gram,
        orthogonal h.initial x]
      ring
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖A (rest o x) + ⟪o,x⟫_ℂ • bisector A o b‖^2 = _
    rw [split_sq hh (unit_bisector h),A.norm_map,← decompose h.initial]

end Distinctions.Observer.EncounterPartner
