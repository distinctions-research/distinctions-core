module

public import Distinctions.Memory.RoundCenter
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Unit-ball coordinates and orthogonal gate action

Choosing coordinates is a conclusion. Their Euclidean dimension is the
dimension of the normalization kernel. A body automorphism transports to
an orthogonal map in the same coordinates used to characterize the states.
-/

noncomputable section
namespace Distinctions.Memory
open Module
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Body V}

abbrev Body.Coords (K : Body V) := EuclideanSpace ℝ (Fin (finrank ℝ K.Dir))

/-- Restrict a gate to the differences, independently of the choice of origin. -/
def Gate.onDir (C : Gate K) : K.Dir ≃ₗ[ℝ] K.Dir where
  toFun v := ⟨C.U v,LinearMap.mem_ker.mpr
    ((Body.preserves C.U.toLinearMap (fun _ hz => C.fwd hz) v).trans
      (LinearMap.mem_ker.mp v.property))⟩
  invFun v := ⟨C.U.symm v,LinearMap.mem_ker.mpr
    ((Body.preserves C.U.symm.toLinearMap (fun _ hz => C.back hz) v).trans
      (LinearMap.mem_ker.mp v.property))⟩
  left_inv v := Subtype.ext (C.U.symm_apply_apply v)
  right_inv v := Subtype.ext (C.U.apply_symm_apply v)
  map_add' v w := Subtype.ext (map_add C.U (v:V) (w:V))
  map_smul' t v := Subtype.ext (map_smul C.U t (v:V))

/-- An affine parametrization of the whole normalization plane. Restricting
to the Euclidean closed ball gives the preparations, and restricting to the
sphere gives precisely the states that lack full support. -/
structure BallChart (K : Body V) where
  center : V
  full : K.Full center
  fixed : ∀ C : Gate K, C.U center = center
  axis : K.Coords ≃ₗ[ℝ] K.Dir
  ball : ∀ z, K.plane center (axis z) ∈ K.K ↔ ‖z‖ ≤ 1
  sphere : ∀ z, (K.plane center (axis z) ∈ K.K ∧ ¬K.Full (K.plane center (axis z))) ↔ ‖z‖ = 1
  orthogonal : ∀ (C : Gate K) z, ‖axis.symm (C.onDir (axis z))‖ = ‖z‖

namespace BallChart
variable (P : BallChart K)

def state (z : K.Coords) := K.plane P.center (P.axis z)

theorem injective : Function.Injective P.state := by
  intro z w h
  exact P.axis.injective (Subtype.ext (add_left_cancel h))

theorem represents {x : V} (hx : K.u x = 1) : ∃! z, P.state z = x := by
  obtain ⟨v,rfl⟩ := Body.normalized_plane P.full.1 hx
  refine ⟨P.axis.symm v,by simp [state],?_⟩
  intro y hy
  exact P.injective (hy.trans (by simp [state]))

def rotation (C : Gate K) : K.Coords ≃ₗᵢ[ℝ] K.Coords :=
  ⟨(P.axis.trans C.onDir).trans P.axis.symm, P.orthogonal C⟩

theorem equivariant (C : Gate K) (z : K.Coords) :
    P.state (P.rotation C z) = C.U (P.state z) := by
  change P.center + (P.axis (P.axis.symm (C.onDir (P.axis z))) : V) =
    C.U (P.center + (P.axis z : V))
  rw [P.axis.apply_symm_apply,map_add,P.fixed]
  rfl

end BallChart

namespace InvariantForm
variable (F : InvariantForm K)

/-- Pull the invariant inner product back to the space of differences. -/
def onDirCore : InnerProductSpace.Core ℝ K.Dir where
  inner x y := F.B x y
  conj_inner_symm x y := by simpa using F.symm y x
  re_inner_nonneg x := F.nonneg x
  add_left x y z := by change F.B ((x:V)+y) z = _; rw [map_add]; rfl
  smul_left x y r := by change F.B (r • (x:V)) y = _; rw [map_smul]; rfl
  definite x hx := by
    by_contra h
    exact (F.pos _ (show (x:V) ≠ 0 from fun hh => h (Subtype.ext hh))).ne' hx

variable [FiniteDimensional ℝ V]

private theorem orthonormal {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : InnerProductSpace.Core ℝ E) :
    ∃ U : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₗ[ℝ] E, ∀ z, A.inner (U z) (U z) = ‖z‖^2 := by
  letI : InnerProductSpace.Core ℝ E := A
  letI : NormedAddCommGroup E := @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ _
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore A
  let U := (stdOrthonormalBasis ℝ E).repr.symm
  refine ⟨U.toLinearEquiv, fun z => ?_⟩
  change ⟪U z,U z⟫ = ‖z‖^2
  rw [real_inner_self_eq_norm_sq,U.norm_map]

theorem scaled_coordinates {R : ℝ} (hr : 0 < R) :
    ∃ T : K.Coords ≃ₗ[ℝ] K.Dir, ∀ z, F.q (T z) = R * ‖z‖^2 := by
  obtain ⟨U,hU⟩ := orthonormal F.onDirCore
  let S := LinearEquiv.smulOfNeZero ℝ K.Dir (Real.sqrt R) (Real.sqrt_pos.mpr hr).ne'
  refine ⟨U.trans S,fun z => ?_⟩
  change F.q (Real.sqrt R • ((U z : K.Dir):V)) = R * ‖z‖^2
  rw [F.scale,Real.sq_sqrt hr.le,show F.q (U z) = ‖z‖^2 from hU z]

theorem unit_ball (hc : IsCompact K.K) {m : V} (hm : K.Full m) (hd : 0 < finrank ℝ K.Dir)
    (h : (F.q '' {x | x ∈ K.K ∧ ¬K.Full x}).Countable) :
    Nonempty (BallChart K) := by
  obtain ⟨c,R,hc',hfix,hR,hb,hs⟩ := F.centered hc hm hd h
  obtain ⟨T,hT⟩ := F.scaled_coordinates hR
  refine ⟨⟨c,hc',hfix,T,fun z => ?_,fun z => ?_,fun C z => ?_⟩⟩
  · rw [hb,hT,show R*‖z‖^2 ≤ R ↔ ‖z‖^2 ≤ 1 from by
      simpa using (mul_le_mul_iff_of_pos_left hR : R*‖z‖^2 ≤ R*1 ↔ ‖z‖^2 ≤ 1)]
    constructor <;> intro h₁ <;> nlinarith [norm_nonneg z]
  · rw [hs,hT]
    constructor
    · intro h₁
      have ht : ‖z‖^2 = 1 := mul_left_cancel₀ hR.ne' (h₁.trans (mul_one _).symm)
      nlinarith [norm_nonneg z]
    · intro h₁
      rw [h₁,one_pow,mul_one]
  · have he := hT (T.symm (C.onDir (T z)))
    rw [T.apply_symm_apply] at he
    have he' : F.q (C.onDir (T z)) = R * ‖z‖^2 := (F.fixed C (T z)).trans (hT z)
    have heq := mul_left_cancel₀ hR.ne' (he.symm.trans he')
    nlinarith [norm_nonneg z,norm_nonneg (T.symm (C.onDir (T z)))]

end InvariantForm
end Distinctions.Memory
