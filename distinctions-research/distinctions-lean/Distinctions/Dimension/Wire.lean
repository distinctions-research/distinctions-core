module

public import Distinctions.Intertwiner.Setup
public import Distinctions.Memory.FixedReadout

@[expose] public section

/-!
# Covariance under a symmetry of the first wire

The argument takes place on the whole product span. First-wire changes
rotate the input of the right-hand velocity but conjugate the output of
the left-hand velocity. Conjugation also preserves the tangent span.
-/
noncomputable section
namespace Distinctions.Memory.Derivation
open Branch Dimension
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] {K : Body V} {H : Body J}
  {D : Pair K H}

namespace Wire

def id (D : Pair K H) : Wire D :=
  ⟨Gate.identity K,Gate.identity H,fun _ _ => rfl⟩

def mul (g h : Wire D) : Wire D where
  single := g.single.compose h.single
  joint := g.joint.compose h.joint
  onProd x y := by
    change g.joint.U (h.joint.U (D.prod x y)) = D.prod (g.single.U (h.single.U x)) y
    rw [h.onProd,g.onProd]

def inverse (g : Wire D) : Wire D where
  single := g.single.inverse
  joint := g.joint.inverse
  onProd x y := by
    change g.joint.U.symm (D.prod x y) = D.prod (g.single.U.symm x) y
    apply g.joint.U.injective
    rw [g.joint.U.apply_symm_apply,g.onProd,g.single.U.apply_symm_apply]

end Wire

theorem rot_mul (Q : BallChart K) (g h : Wire D) (x : K.Coords) :
    rot Q (g.mul h) x = rot Q g (rot Q h x) := by
  apply Q.injective
  simp only [rot,Q.equivariant]
  rfl

theorem rot_inverse (Q : BallChart K) (g : Wire D) (x : K.Coords) :
    rot Q g.inverse x = (rot Q g).symm x := by
  apply (rot Q g).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Q.injective
  simp only [rot,Q.equivariant]
  exact g.single.U.apply_symm_apply _

theorem axis_rot (Q : BallChart K) (g : Wire D) (x : K.Coords) :
    axis Q (rot Q g x) = g.single.U (axis Q x) := by
  change (Q.axis (Q.axis.symm (g.single.onDir (Q.axis x))) : V) = _
  rw [Q.axis.apply_symm_apply]
  rfl

variable [FiniteDimensional ℝ J]

def twist (g : Wire D) (B : Op J) : Op J :=
  (Reader.point g.joint).1 * B * (Reader.point g.joint).2

theorem twist_apply (g : Wire D) (B : Op J) (z : J) :
    twist g B z = g.joint.U (B (g.joint.U.symm z)) := rfl

theorem twist_id (D : Pair K H) (B : Op J) : twist (Wire.id D) B = B :=
  ContinuousLinearMap.ext fun _ => rfl

theorem twist_mul (g h : Wire D) (B : Op J) :
    twist (g.mul h) B = twist g (twist h B) :=
  ContinuousLinearMap.ext fun _ => rfl

theorem twist_add (g : Wire D) (A B : Op J) :
    twist g (A+B) = twist g A + twist g B := by
  simp only [twist,mul_add,add_mul]

theorem twist_smul (g : Wire D) (r : ℝ) (B : Op J) :
    twist g (r • B) = r • twist g B := by
  apply ContinuousLinearMap.ext
  intro z
  rw [twist_apply,ContinuousLinearMap.smul_apply,map_smul,ContinuousLinearMap.smul_apply,twist_apply]

theorem twist_generator {B : Op J} (g : Wire D) (hb : Generator H B) :
    Generator H (twist g B) := by
  obtain ⟨f,hf,hd,hp⟩ := hb
  refine ⟨fun t => twist g (f t),?_,?_,?_⟩
  · change twist g (f 0) = 1
    rw [hf]
    exact ContinuousLinearMap.ext fun z => g.joint.U.apply_symm_apply z
  · simpa only [twist,mul_zero,zero_mul,zero_add,add_zero] using
      ((hasDerivAt_const (0:ℝ) (Reader.point g.joint).1).mul hd).mul
        (hasDerivAt_const (0:ℝ) (Reader.point g.joint).2)
  · exact fun t z hz => g.joint.fwd (hp t _ (g.joint.back hz))

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ J] in
theorem coords_rot (Q : BallChart K) (g : Wire D) (x : V) :
    Q.coords (g.single.U x) = rot Q g (Q.coords x) := by
  apply Q.axis.injective
  apply Subtype.ext
  change (Q.axis (Q.coords (g.single.U x)) : V) = axis Q (rot Q g (Q.coords x))
  rw [axis_rot,Q.coords_apply,show axis Q (Q.coords x) = x - K.u x • Q.center from Q.coords_apply x,
    map_sub,map_smul,Q.fixed]
  have hu : K.u (g.single.U x) = K.u x :=
    Body.preserves g.single.U.toLinearMap (fun _ h => g.single.fwd h) x
  rw [hu]

omit [FiniteDimensional ℝ V] in
theorem left_joint (P : Registration D) (g : Wire D) (z : J) :
    D.left (g.joint.U z) = g.single.U (D.left z) := by
  have he : D.left.comp g.joint.U.toLinearMap = g.single.U.toLinearMap.comp D.left := by
    apply P.wiring.product_ext
    intro x hx y hy
    change D.left (g.joint.U (D.prod x y)) = g.single.U (D.left (D.prod x y))
    rw [g.onProd,D.fst (g.single.fwd hx) hy,D.fst hx hy]
  exact LinearMap.congr_fun he z

omit [FiniteDimensional ℝ V] in
theorem right_joint (P : Registration D) (g : Wire D) (z : J) :
    D.right (g.joint.U z) = D.right z := by
  have he : D.right.comp g.joint.U.toLinearMap = D.right := by
    apply P.wiring.product_ext
    intro x hx y hy
    change D.right (g.joint.U (D.prod x y)) = D.right (D.prod x y)
    rw [g.onProd,D.snd (g.single.fwd hx) hy,D.snd hx hy]
  exact LinearMap.congr_fun he z

theorem alpha_twist (P : Registration D) (Q : BallChart K) (g : Wire D) (B : Op J)
    (x y : K.Coords) : alpha D Q (twist g B) y (rot Q g x) = rot Q g (alpha D Q B y x) := by
  change Q.coords (D.left (twist g B (D.prod (axis Q (rot Q g x)) (axis Q y)))) = _
  rw [twist_apply,axis_rot,← g.onProd,g.joint.U.symm_apply_apply,left_joint P,coords_rot]
  rfl

theorem beta_twist (P : Registration D) (Q : BallChart K) (g : Wire D) (B : Op J)
    (x y : K.Coords) : beta D Q (twist g B) (rot Q g x) y = beta D Q B x y := by
  change Q.coords (D.right (twist g B (D.prod (axis Q (rot Q g x)) (axis Q y)))) = _
  rw [twist_apply,axis_rot,← g.onProd,g.joint.U.symm_apply_apply,right_joint P]
  rfl

def angular (Q : BallChart K) (g : Wire D) :
    (K.Coords →ₗ[ℝ] K.Coords) →ₗ[ℝ] (K.Coords →ₗ[ℝ] K.Coords) where
  toFun A := (rot Q g).toLinearEquiv.toLinearMap.comp
    (A.comp (rot Q g).symm.toLinearEquiv.toLinearMap)
  map_add' A B := by
    apply LinearMap.ext
    intro x
    exact map_add (rot Q g) (A ((rot Q g).symm x)) (B ((rot Q g).symm x))
  map_smul' r A := by
    apply LinearMap.ext
    intro x
    exact map_smul (rot Q g) r (A ((rot Q g).symm x))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ J] in
theorem tangent_conjugate (Q : BallChart K) (g : Wire D)
    {A : K.Coords →ₗ[ℝ] K.Coords} (h : A ∈ tangents (rot Q (D:=D))) :
    angular Q g A ∈ tangents (rot Q (D:=D)) := by
  obtain ⟨c,d,rfl,h₀,hd,hc⟩ := h
  let U := (rot Q g).toContinuousLinearEquiv.toContinuousLinearMap
  let W := (rot Q g).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun t => U * c t * W,U * d * W,rfl,?_,?_,?_⟩
  · change U * c 0 * W = 1
    rw [h₀,mul_one]
    exact ContinuousLinearMap.ext fun x => (rot Q g).apply_symm_apply x
  · simpa only [mul_zero,zero_mul,zero_add,add_zero] using
      ((hasDerivAt_const (0:ℝ) U).mul hd).mul (hasDerivAt_const (0:ℝ) W)
  · intro t
    obtain ⟨i,hi⟩ := hc t
    refine ⟨g.mul (i.mul g.inverse),fun x => ?_⟩
    change rot Q g (c t ((rot Q g).symm x)) = _
    rw [rot_mul,rot_mul,rot_inverse,hi]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ J] in
theorem span_conjugate (Q : BallChart K) (g : Wire D)
    {A : K.Coords →ₗ[ℝ] K.Coords}
    (h : A ∈ Submodule.span ℝ (tangents (rot Q (D:=D)))) :
    angular Q g A ∈ Submodule.span ℝ (tangents (rot Q (D:=D))) := by
  induction h using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span (tangent_conjugate Q g ha)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem alpha_span_twist (P : Registration D) (Q : BallChart K) (g : Wire D)
    (B : Op J) (y : K.Coords)
    (h : alpha D Q B y ∈ Submodule.span ℝ (tangents (rot Q (D:=D)))) :
    alpha D Q (twist g B) y ∈ Submodule.span ℝ (tangents (rot Q (D:=D))) := by
  have he : alpha D Q (twist g B) y = angular Q g (alpha D Q B y) := by
    apply LinearMap.ext
    intro x
    obtain ⟨u,rfl⟩ := (rot Q g).surjective x
    change _ = rot Q g (alpha D Q B y ((rot Q g).symm (rot Q g u)))
    rw [LinearIsometryEquiv.symm_apply_apply,alpha_twist P]
  rw [he]
  exact span_conjugate Q g h

end Distinctions.Memory.Derivation
