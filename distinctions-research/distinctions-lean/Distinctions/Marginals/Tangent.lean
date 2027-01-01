module

public import Distinctions.Intertwiner.Setup
public import Distinctions.Dimension.MarginalTangent

@[expose] public section

/-!
# Two marginal velocity fields in the recovered ball

Fix one physical partner. The derivative of either output on the
other port is an affine field on the ball. Its constant term vanishes
by testing antipodes. Skewness extends linearly to arbitrary partners.
-/
noncomputable section
namespace Distinctions.Memory.Derivation
open Branch Dimension Module Filter Topology
open scoped RealInnerProductSpace
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {B : Op J}

variable (D : Pair K H) (Q : BallChart K)

theorem coord_state (x : K.Coords) : Q.coords (Q.state x) = x := by
  apply Q.axis.injective
  apply Subtype.ext
  have hm : K.u (Q.state x) = 1 := by
    change K.u (Q.center + (Q.axis x : V)) = 1
    rw [map_add,K.normed Q.full.1,LinearMap.mem_ker.mp (Q.axis x).property,add_zero]
  rw [Q.coords_apply,hm,one_smul]
  exact add_sub_cancel_left _ _

theorem coord_ball {x : V} (hx : x ∈ K.K) : ‖Q.coords x‖ ≤ 1 := by
  apply (Q.ball _).mp
  change Q.state (Q.coords x) ∈ K.K
  rwa [Q.state_coords hx]

theorem coord_sphere {x : V} (hx : x ∈ K.K) :
    ‖Q.coords x‖ = 1 ↔ ¬K.Full x := by
  rw [← Q.sphere]
  change (Q.state (Q.coords x) ∈ K.K ∧ ¬K.Full (Q.state (Q.coords x))) ↔ _
  rw [Q.state_coords hx,and_iff_right hx]

abbrev spatial (Q : BallChart K) (L : J →ₗ[ℝ] V) : J →L[ℝ] K.Coords :=
  Q.coords.comp L.toContinuousLinearMap

private theorem port (hb : Generator H B) (F : V →ₗ[ℝ] J) (L : J →ₗ[ℝ] V)
    (hL : ∀ z ∈ H.K, L z ∈ K.K)
    (hF : ∀ v ∈ K.K, F v ∈ H.K ∧ L (F v) = v) :
    Q.coords (L (B (F Q.center))) = 0 ∧
    Skew (Q.coords.toLinearMap ∘ₗ L ∘ₗ B.toLinearMap ∘ₗ F ∘ₗ K.Dir.subtype ∘ₗ Q.axis.toLinearMap) := by
  obtain ⟨c,h₀,hd,hc⟩ := hb
  apply marginal_tangent
  intro x hx
  obtain ⟨hmem,he⟩ := hF _ ((Q.ball x).mpr hx.le)
  change L (F (Q.state x)) = Q.state x at he
  refine ⟨fun t => Q.coords (L (c t (F (Q.state x)))),?_,?_,?_⟩
  · dsimp only
    rw [h₀,ContinuousLinearMap.one_apply,he,coord_state]
  · exact Eventually.of_forall fun t => coord_ball Q (hL _ (hc t _ hmem))
  have hd' := hd.clm_apply (hasDerivAt_const (0 : ℝ) (F (Q.state x)))
  simp only [map_zero,add_zero] at hd'
  have hh := (spatial Q L).hasFDerivAt.comp_hasDerivAt 0 hd'
  change HasDerivAt _ (Q.coords (L (B (F (Q.axis x)))) + Q.coords (L (B (F Q.center)))) 0
  rw [add_comm,← map_add,← map_add,← map_add,← map_add]
  exact hh

theorem front_skew (hb : Generator H B) {b : V} (hm : b ∈ K.K) :
    Q.coords (D.left (B (D.prod Q.center b))) = 0 ∧ Skew (front D Q B b) :=
  port Q hb (D.prod.flip b) D.left (fun _ hz => D.left_mem hz)
    (fun _ hx => ⟨D.valid hx hm,D.fst hx hm⟩)

theorem back_skew (hb : Generator H B) {b : V} (hm : b ∈ K.K) :
    Q.coords (D.right (B (D.prod b Q.center))) = 0 ∧ Skew (back D Q B b) :=
  port Q hb (D.prod b) D.right (fun _ hz => D.right_mem hz)
    (fun _ hx => ⟨D.valid hm hx,D.snd hm hx⟩)

theorem alpha_skew (hb : Generator H B) (y : K.Coords) : Skew (alpha D Q B y) := by
  suffices ∀ b : V, Skew (front D Q B b) from this (axis Q y)
  intro b
  have hm : b ∈ Submodule.span ℝ K.K := by rw [K.spans]; trivial
  induction hm using Submodule.span_induction with
  | mem _ h => exact (front_skew D Q hb h).2
  | zero => intro x z; simp [front]
  | add a b _ _ ha hb =>
    intro x z
    have he (w : K.Coords) : front D Q B (a+b) w = front D Q B a w + front D Q B b w := by
      simp [front]
    rw [he,he,inner_add_left,inner_add_right,ha,hb,neg_add]
  | smul r b _ h =>
    intro x z
    have he (w : K.Coords) : front D Q B (r • b) w = r • front D Q B b w := by
      simp [front]
    rw [he,he,real_inner_smul_left,real_inner_smul_right,h,mul_neg]

end Distinctions.Memory.Derivation
