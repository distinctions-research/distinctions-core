module

public import Distinctions.Marginals.Decoupled
public import Distinctions.Dimension.Reciprocity
public import Distinctions.Intertwiner.Generators

@[expose] public section

/-!
# Reciprocity from the retained branch of one reader

If the second marginal evolves autonomously, its boundary inputs
remain pure along the exponential of the generator. A fixed readout
remains nonconstant near zero. Consequently the first marginal is
independent of the second input near zero. Differentiation gives
the kernel inclusion for every body generator.
-/
noncomputable section
namespace Distinctions.Memory.Derivation
open Branch Dimension Module Filter Topology
open scoped RealInnerProductSpace
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {B : Op J}

open NormedSpace
variable {D : Pair K H} (P : Registration D) (Q : BallChart K) (R : Reader D)

private theorem curve_deriv (B : Op J) (z : J) (t : ℝ) :
    HasDerivAt (fun s => exp ℝ (s • B) z) (B (exp ℝ (t • B) z)) t := by
  letI := FiniteDimensional.complete ℝ J
  simpa only [map_zero,add_zero,ContinuousLinearMap.mul_apply] using
    (hasDerivAt_exp_smul_const' B t).clm_apply (hasDerivAt_const t z)

include P in
theorem right_stays_pure (hb : Generator H B) (h : beta D Q B = 0)
    {x : V} (hx : x ∈ K.K) (t : ℝ) (y : K.Coords) (hy : ‖y‖ = 1) :
    K.Pure (D.right (exp ℝ (t • B) (D.prod x (Q.state y)))) := by
  have hy' : Q.state y ∈ K.K := (Q.ball _).mpr hy.le
  have hm := D.right_mem (hb.exp_mem P.pairCompact t _ (D.valid hx hy'))
  apply P.access.boundary_pure P.compact hm
  apply (coord_sphere Q hm).mp
  have hn := radius_fixed (spatial Q D.right) (back_skew D Q hb Q.full.1).2
    (decoupled_right P Q hb h) _ (curve_deriv B (D.prod x (Q.state y))) t
  change ‖Q.coords (D.right (exp ℝ (t • B) (D.prod x (Q.state y))))‖ =
    ‖Q.coords (D.right (exp ℝ ((0:ℝ) • B) (D.prod x (Q.state y))))‖ at hn
  rw [hn,zero_smul,exp_zero,ContinuousLinearMap.one_apply,D.snd hx hy',coord_state,hy]

private def offset (D : Pair K H) (Q : BallChart K) (B : Op J) (x : V) (t : ℝ) :
    K.Coords →ₗ[ℝ] J :=
  (exp ℝ (t • B)).toLinearMap ∘ₗ D.prod x ∘ₗ K.Dir.subtype ∘ₗ Q.axis.toLinearMap

private theorem offset_readable (B : Op J) {x : V} (hx : x ∈ K.K) :
    ∀ᶠ t in 𝓝 (0:ℝ), R.test.comp (D.right.comp (offset D Q B x t)) ≠ 0 := by
  let u := Q.coords R.r - Q.coords R.s
  have hu : axis Q u = R.r - R.s := by
    simp only [axis,u,map_sub,Submodule.coe_sub,Q.coords_apply,K.normed R.yes.1,
      K.normed R.no.1,one_smul]
    abel
  let f (t : ℝ) := R.test (D.right (offset D Q B x t u))
  have hc : ContinuousAt f 0 :=
    (R.test.comp D.right).continuous_of_finiteDimensional.continuousAt.comp
      (curve_deriv B (D.prod x (axis Q u)) 0).continuousAt
  have he : f 0 = 1 := by
    change R.test (D.right (exp ℝ ((0:ℝ) • B) (D.prod x (axis Q u)))) = 1
    rw [zero_smul,exp_zero,ContinuousLinearMap.one_apply,hu,map_sub,map_sub,
      D.snd hx R.yes.1,D.snd hx R.no.1,map_sub,R.hit,R.miss,sub_zero]
  filter_upwards [hc.eventually_ne (he ▸ one_ne_zero)] with t ht
  exact fun e => ht (LinearMap.congr_fun e u)

include P R in
private theorem vanishing (hd : 2 ≤ finrank ℝ K.Dir)
    (hb : Generator H B) (h : beta D Q B = 0) {x : V} (hx : x ∈ K.K) (y : K.Coords) :
    D.left (B (D.prod x (axis Q y))) = 0 := by
  let z (t : ℝ) := exp ℝ (t • B) (D.prod x Q.center)
  let f (t : ℝ) := D.left (exp ℝ (t • B) (D.prod x (axis Q y)))
  have he (t : ℝ) (v : K.Coords) :
      z t + offset D Q B x t v = exp ℝ (t • B) (D.prod x (Q.state v)) := by
    change z t + exp ℝ (t • B) (D.prod x (axis Q v)) =
      exp ℝ (t • B) (D.prod x (Q.center + axis Q v))
    rw [map_add,map_add]
  have heq : f =ᶠ[𝓝 0] fun _ => (0:V) := by
    filter_upwards [offset_readable Q R B hx] with t ht
    have hd' : 2 ≤ finrank ℝ K.Coords := by
      rw [finrank_euclideanSpace_fin]; exact hd
    have hl := Reciprocity.left_independent R hd' (z:=z t)
      (B:=offset D Q B x t) (fun v hv => by
        rw [he]; exact hb.exp_mem P.pairCompact t _ (D.valid hx ((Q.ball v).mpr hv.le)))
      (fun v hv => by rw [he]; exact right_stays_pure P Q hb h hx t v hv) ht y
    rw [map_add,add_eq_left] at hl
    exact hl
  have hd₀ := curve_deriv B (D.prod x (axis Q y)) 0
  rw [zero_smul,exp_zero,ContinuousLinearMap.one_apply] at hd₀
  have hdf : HasDerivAt f (D.left (B (D.prod x (axis Q y)))) 0 :=
    D.left.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd₀
  exact hdf.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq heq)

include P R in
theorem reciprocity (hd : 2 ≤ finrank ℝ K.Dir)
    (hb : Generator H B) (h : beta D Q B = 0) : alpha D Q B = 0 := by
  apply LinearMap.ext
  intro y
  have he : D.left ∘ₗ B.toLinearMap ∘ₗ D.prod.flip (axis Q y) = 0 := by
    apply LinearMap.ext_on K.spans
    intro x hx
    exact vanishing P Q R hd hb h hx y
  apply LinearMap.ext
  intro x
  change Q.coords ((D.left ∘ₗ B.toLinearMap ∘ₗ D.prod.flip (axis Q y)) (axis Q x)) = 0
  rw [he,LinearMap.zero_apply,map_zero]

end Distinctions.Memory.Derivation
