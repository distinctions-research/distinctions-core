module

public import Distinctions.Marginals.Tangent
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# A vanishing marginal slice freezes the corresponding radius

The spatial identity first holds on physical products. Spanning
extends it to any joint vector, including the correlated states through
which the trajectory may pass. Its squared norm then has zero derivative.
-/
noncomputable section
namespace Distinctions.Memory.Derivation
open Branch Dimension Module Filter Topology
open scoped RealInnerProductSpace
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {B : Op J}

variable {D : Pair K H} (P : Registration D) (Q : BallChart K)

include P in
omit [FiniteDimensional ℝ V] in
private theorem prod_identity {f g : J →ₗ[ℝ] K.Coords}
    (h : ∀ x ∈ K.K, ∀ y ∈ K.K, f (D.prod x y) = g (D.prod x y))
    (z : J) : f z = g z := by
  suffices f = g by rw [this]
  apply LinearMap.ext_on P.wiring.spans
  rintro _ ⟨x,y,rfl⟩
  suffices f.comp (D.prod.flip y) = g.comp (D.prod.flip y) from LinearMap.congr_fun this x
  apply LinearMap.ext_on K.spans
  intro a ha
  suffices f.comp (D.prod a) = g.comp (D.prod a) from LinearMap.congr_fun this y
  apply LinearMap.ext_on K.spans
  exact h a ha

include P in
theorem decoupled_left (hb : Generator H B) (ha : alpha D Q B = 0) (z : J) :
    Q.coords (D.left (B z)) = front D Q B Q.center (Q.coords (D.left z)) := by
  refine prod_identity P (f:=Q.coords.toLinearMap ∘ₗ D.left ∘ₗ B.toLinearMap)
    (g:=front D Q B Q.center ∘ₗ Q.coords.toLinearMap ∘ₗ D.left) ?_ z
  intro x hx y hy
  change Q.coords (D.left (B (D.prod x y))) = front D Q B Q.center (Q.coords (D.left (D.prod x y)))
  rw [D.fst hx hy]
  have hx' : x = Q.center + axis Q (Q.coords x) := (Q.state_coords hx).symm
  have hy' : y = Q.center + axis Q (Q.coords y) := (Q.state_coords hy).symm
  have e : Q.coords (D.left (B (D.prod (axis Q (Q.coords x)) (axis Q (Q.coords y))))) = 0 :=
    LinearMap.congr_fun (LinearMap.congr_fun ha (Q.coords y)) (Q.coords x)
  conv_lhs => rw [hx',map_add,LinearMap.add_apply,map_add,map_add,map_add,
    (front_skew D Q hb hy).1,zero_add,hy',map_add,map_add,map_add,map_add,e,add_zero]
  rfl

include P in
theorem decoupled_right (hb : Generator H B) (ha : beta D Q B = 0) (z : J) :
    Q.coords (D.right (B z)) = back D Q B Q.center (Q.coords (D.right z)) := by
  refine prod_identity P (f:=Q.coords.toLinearMap ∘ₗ D.right ∘ₗ B.toLinearMap)
    (g:=back D Q B Q.center ∘ₗ Q.coords.toLinearMap ∘ₗ D.right) ?_ z
  intro x hx y hy
  change Q.coords (D.right (B (D.prod x y))) = back D Q B Q.center (Q.coords (D.right (D.prod x y)))
  rw [D.snd hx hy]
  have hx' : x = Q.center + axis Q (Q.coords x) := (Q.state_coords hx).symm
  have hy' : y = Q.center + axis Q (Q.coords y) := (Q.state_coords hy).symm
  have e : Q.coords (D.right (B (D.prod (axis Q (Q.coords x)) (axis Q (Q.coords y))))) = 0 :=
    LinearMap.congr_fun (LinearMap.congr_fun ha (Q.coords x)) (Q.coords y)
  conv_lhs => rw [hy',map_add,map_add,map_add,map_add,
    (back_skew D Q hb hx).1,zero_add,hx',map_add,LinearMap.add_apply,map_add,map_add,map_add,e,add_zero]
  rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ J] in
theorem radius_fixed (C : J →L[ℝ] K.Coords) {A : K.Coords →ₗ[ℝ] K.Coords}
    (ha : Skew A) (he : ∀ z, C (B z) = A (C z)) (f : ℝ → J)
    (hf : ∀ t, HasDerivAt f (B (f t)) t) (t : ℝ) : ‖C (f t)‖ = ‖C (f 0)‖ := by
  have h (s : ℝ) : HasDerivAt (fun u => ‖C (f u)‖^2) 0 s := by
    have hd := (C.hasFDerivAt.comp_hasDerivAt s (hf s)).norm_sq
    simp only [Function.comp_apply,he] at hd
    have he' := ha (C (f s)) (C (f s))
    rw [real_inner_comm (C (f s))] at he'
    rw [show 2 * ⟪C (f s),A (C (f s))⟫ = 0 by linarith] at hd
    exact hd
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0)

end Distinctions.Memory.Derivation
