module

public import Distinctions.Core.FiniteMatrixQuantum
public import Distinctions.Memory.Geometry

@[expose] public section

/-!
# Coordinates for a single three-direction memory

The closed Euclidean ball parametrizes the full set of positive
semidefinite unit-trace complex two-by-two matrices. Every calibrated
direction becomes a projection whose trace pairing gives the probability.
The argument makes no assumption about a joint matrix representation.
-/
noncomputable section
namespace Distinctions.Memory
open Matrix FiniteMatrixQuantum Module
open scoped RealInnerProductSpace ComplexOrder

namespace Bloch
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Standard Pauli convention in real and imaginary components. -/
def rho (x : Space) : Qubit :=
  !![⟨(1 + x 2) / 2,0⟩, ⟨x 0 / 2,-(x 1 / 2)⟩;
     ⟨x 0 / 2,x 1 / 2⟩, ⟨(1 - x 2) / 2,0⟩]

def vector (A : Qubit) : Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![2 * (A 1 0).re, 2 * (A 1 0).im, (A 0 0).re - (A 1 1).re]

theorem pauli (x : Space) :
    rho x = (1/2 : ℝ) • ((1 : Qubit) + x 0 • X + x 1 • Y + x 2 • Z) := by
  ext i k
  apply Complex.ext
  all_goals fin_cases i <;> fin_cases k <;>
    simp [rho,X,Y,Z,one_apply,Complex.smul_re,Complex.smul_im] <;> ring

theorem normalized (x : Space) : (rho x).trace = 1 := by
  apply Complex.ext <;> simp [trace_fin_two,rho]
  ring

theorem hermitian (x : Space) : (rho x).IsHermitian := by
  unfold IsHermitian
  ext i k
  apply Complex.ext
  all_goals fin_cases i <;> fin_cases k <;> simp [rho]

theorem probability (x n : Space) : mean (rho x) (rho n) = (1 + ⟪n,x⟫)/2 := by
  simp [mean,trace_fin_two,rho,mul_fin_two,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply]
  ring

theorem square (x : Space) : rho x * rho x +
    diagonal (fun _ => (((1 - ‖x‖ ^ 2)/4 : ℝ) : ℂ)) = rho x := by
  rw [← real_inner_self_eq_norm_sq]
  ext i k
  apply Complex.ext
  all_goals fin_cases i <;> fin_cases k <;>
    simp [rho,mul_fin_two,diagonal_apply,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply] <;>
      ring

theorem projection (x : Space) (hx : ‖x‖ = 1) : rho x * rho x = rho x := by
  simpa [hx] using square x

theorem positive (x : Space) (hx : ‖x‖ ≤ 1) : Density (rho x) := by
  have h := posSemidef_conjTranspose_mul_self (rho x)
  rw [(hermitian x).eq] at h
  refine ⟨?_,normalized x⟩
  have ha := square x
  rw [← ha]
  apply h.add
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℂ) ≤ (((1-‖x‖^2)/4:ℝ):ℂ)
  rw [Complex.nonneg_iff]
  simp only [Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨by nlinarith [norm_nonneg x],trivial⟩

theorem density_iff (x : Space) : Density (rho x) ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h => ?_,positive x⟩
  by_cases hx : x = 0
  · simp [hx]
  let n := -(‖x‖⁻¹ • x)
  have hn : ‖n‖ = 1 := by
    rw [norm_neg,norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have he := h.nonneg (positive n hn.le).psd
  rw [probability,show n = _ from rfl,inner_neg_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)] at he
  linarith

theorem vector_rho (x : Space) : vector (rho x) = x := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  rw [vector,ContinuousLinearEquiv.apply_symm_apply]
  funext i
  change ![_,_,_] i = x i
  fin_cases i <;> simp [rho] <;> ring

theorem rho_vector {A : Qubit} (h : Density A) : rho (vector A) = A := by
  have hr := congrArg Complex.re h.normalized
  simp [trace_fin_two] at hr
  have ha (i k : Fin 2) : star (A k i) = A i k :=
    congrArg (fun M : Qubit => M i k) h.psd.isHermitian.eq
  have h₀ := Complex.conj_eq_iff_im.mp (ha 0 0)
  have h₁ := Complex.conj_eq_iff_im.mp (ha 1 1)
  have he := congrArg Complex.re (ha 0 1)
  have hi := congrArg Complex.im (ha 0 1)
  simp only [Complex.star_def,Complex.conj_re,Complex.conj_im] at he hi
  have hv (i : Fin 3) : vector A i =
      ![2 * (A 1 0).re,2 * (A 1 0).im,(A 0 0).re - (A 1 1).re] i := rfl
  ext i k
  apply Complex.ext
  all_goals fin_cases i <;> fin_cases k <;> simp [rho,hv] <;> linarith

theorem injective : Function.Injective rho := Function.LeftInverse.injective vector_rho

def densityEquiv : {x : Space // ‖x‖ ≤ 1} ≃ {A : Qubit // Density A} where
  toFun x := ⟨rho x,positive x x.property⟩
  invFun A := ⟨vector A, (density_iff _).mp (by rw [rho_vector A.property]; exact A.property)⟩
  left_inv x := Subtype.ext (vector_rho x)
  right_inv A := Subtype.ext (rho_vector A.property)

/-- Convex mixing uses precisely the same parameter in both models. -/
theorem rho_mix (p : ℝ) (x y : Space) :
    rho (mix p x y) = mix p (rho x) (rho y) := by
  ext i k
  apply Complex.ext
  all_goals fin_cases i <;> fin_cases k <;>
    simp [mix,rho,Complex.smul_re,Complex.smul_im,PiLp.add_apply,PiLp.smul_apply] <;>
      ring

theorem projection_iff (x : Space) : rho x * rho x = rho x ↔ ‖x‖ = 1 := by
  refine ⟨fun h => ?_,projection x⟩
  have he := probability x x
  rw [mean,h,normalized,Complex.one_re,real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg x]

theorem projections {A : Qubit} (h : Density A) :
    A * A = A ↔ ∃! x : Space, ‖x‖ = 1 ∧ rho x = A := by
  constructor
  · intro hp
    refine ⟨vector A,⟨(projection_iff _).mp ?_,rho_vector h⟩,?_⟩
    · rwa [rho_vector h]
    · intro y hy
      exact injective (hy.2.trans (rho_vector h).symm)
  · rintro ⟨x,⟨hx,rfl⟩,_⟩
    exact projection x hx

end Bloch

namespace Registration
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H}

theorem bloch (P : Registration D) (hd : Module.finrank ℝ K.Dir = 3) :
    ∃ (Q : BallChart K) (U : K.Coords ≃ₗᵢ[ℝ] Bloch.Space),
      (∀ z, Q.state z ∈ K.K ↔ Density (Bloch.rho (U z))) ∧
      (∀ A : Qubit, Density A → ∃! z, Q.state z ∈ K.K ∧ Bloch.rho (U z) = A) ∧
      ∀ n : K.Coords, ‖n‖ = 1 →
        ∃ R : Reader D, P.access.available R ∧ P.access.binary R.effect ∧
          ∀ z, R.effect (Q.state z) = mean (Bloch.rho (U z)) (Bloch.rho (U n)) := by
  obtain ⟨Q⟩ := P.ball
  let U : K.Coords ≃ₗᵢ[ℝ] Bloch.Space := by
    unfold Body.Coords
    rw [hd]
    exact LinearIsometryEquiv.refl ℝ Bloch.Space
  have he (z : K.Coords) : Q.state z ∈ K.K ↔ Density (Bloch.rho (U z)) := by
    rw [Bloch.density_iff,U.norm_map]
    exact Q.ball z
  refine ⟨Q,U,he,?_,?_⟩
  · intro A ha
    obtain ⟨z,hz⟩ := U.surjective (Bloch.vector A)
    have hh : Bloch.rho (U z) = A := by rw [hz,Bloch.rho_vector ha]
    exact ⟨z,⟨(he z).mpr (hh.symm ▸ ha),hh⟩,
      fun w hw => U.injective (Bloch.injective (hw.2.trans hh.symm))⟩
  · intro n hn
    obtain ⟨R,hR,hb,_,_,hf⟩ := Q.all_directions P.access n hn
    refine ⟨R,hR,hb,fun z => ?_⟩
    rw [hf,Bloch.probability,U.inner_map_map]

end Registration
end Distinctions.Memory
