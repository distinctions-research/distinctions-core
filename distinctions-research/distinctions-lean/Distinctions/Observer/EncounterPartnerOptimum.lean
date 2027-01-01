module

public import Distinctions.Observer.EncounterPartnerBisector

@[expose] public section

/-!
# Sharp simultaneous guarantee

The two input promises are tested separately. A projection onto
the constructed rows realizes the transition probability. The
job score below credits all missing weight with a half-swap.
-/

noncomputable section
namespace Distinctions.Observer.EncounterPartner
open scoped InnerProductSpace ComplexConjugate

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ X] [FiniteDimensional ℂ E]

variable {A : X →ₗᵢ[ℂ] E} {o : X} {b : E}

theorem read_returned (h : Promises A o b) : detect (rows h) b = amplitude • o := by
  apply ext_inner_left ℂ
  intro x
  rw [dual]
  change ⟪A (rest o x) + ⟪o,x⟫_ℂ • bisector A o b,b⟫_ℂ = _
  rw [inner_add_left,h.gram,orthogonal h.initial x,inner_smul_left,
    inner_conj_symm,bisector,inner_smul_left,inner_add_left,h.gram,
    unit_inner h.initial,unit_inner h.returned,inner_smul_right,amplitude]
  simp only [coeff,Complex.conj_ofReal]
  ring

theorem read_fresh (h : Promises A o b) (x : X) :
    detect (rows h) (A x) = rest o x + (amplitude * ⟪o,x⟫_ℂ) • o := by
  have hh : ⟪b,A x⟫_ℂ = ⟪o,x⟫_ℂ / 3 := by
    simpa only [inner_conj_symm,map_div₀,map_ofNat] using congrArg conj (h.gram x)
  apply ext_inner_left ℂ
  intro y
  rw [dual]
  change ⟪A (rest o y) + ⟪o,y⟫_ℂ • bisector A o b,A x⟫_ℂ = _
  rw [inner_add_left,A.inner_map_map,inner_smul_left,
    inner_conj_symm,bisector,inner_smul_left,inner_add_left,A.inner_map_map,
    hh,inner_add_right,inner_smul_right,amplitude]
  simp only [rest,inner_sub_left,inner_smul_left,inner_conj_symm,
    inner_sub_right,inner_smul_right,coeff,Complex.conj_ofReal]
  ring

theorem attained (h : Promises A o b) : Guarantees A b (detect (rows h)) (2/3) := by
  constructor
  · intro x
    rw [read_fresh,split_sq (orthogonal h.initial x) h.initial,norm_mul,mul_pow,
      amplitude_sq,decompose h.initial x]
    nlinarith [sq_nonneg ‖rest o x‖]
  · rw [read_returned,norm_smul,h.initial,mul_one,amplitude_sq]

theorem optimum (h : Promises A o b) (p : ℝ) :
    (∃ G : X →ₗᵢ[ℂ] E, Guarantees A b (detect G) p) ↔ p ≤ 2/3 := by
  constructor
  · rintro ⟨G,hg⟩
    exact upper h (contract G) hg
  · intro hp
    exact ⟨rows h,fun x => (mul_le_mul_of_nonneg_right hp
      (sq_nonneg ‖x‖)).trans ((attained h).1 x),hp.trans (attained h).2⟩

theorem best_half_credit (h : Promises A o b) (q : ℝ) :
    (∃ G : X →ₗᵢ[ℂ] E, Guarantees A b (detect G) (2*q-1)) ↔ q ≤ 5/6 := by
  rw [optimum h]
  constructor <;> intro hh <;> linarith

end Distinctions.Observer.EncounterPartner
