module

public import Distinctions.Intertwiner.Slices
public import Distinctions.Memory.Onset

@[expose] public section

/-!
# Marginal velocities and first-wire symmetries

A generator is a two-sided derivative of channels through identity.
The wire symmetries below need only preserve the two convex bodies.
They may form a larger group than the physically permitted controls.
-/
noncomputable section
namespace Distinctions.Memory.Derivation
open Branch Dimension
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] {K : Body V} {H : Body J}

def Generator (H : Body J) (B : Op J) : Prop :=
  ∃ c : ℝ → Op J, c 0 = 1 ∧ HasDerivAt c B 0 ∧ ∀ t z, z ∈ H.K → c t z ∈ H.K

structure Wire (D : Pair K H) where
  single : Gate K
  joint : Gate H
  onProd : ∀ x y, joint.U (D.prod x y) = D.prod (single.U x) y

variable (D : Pair K H) (Q : BallChart K)

def rot (Q : BallChart K) {D : Pair K H} (g : Wire D) := Q.rotation g.single

def axis (x : K.Coords) : V := Q.axis x

variable [FiniteDimensional ℝ V]
def front (B : Op J) (b : V) : K.Coords →ₗ[ℝ] K.Coords :=
  Q.coords.toLinearMap ∘ₗ D.left ∘ₗ B.toLinearMap ∘ₗ D.prod.flip b ∘ₗ
    K.Dir.subtype ∘ₗ Q.axis.toLinearMap

def back (B : Op J) (b : V) : K.Coords →ₗ[ℝ] K.Coords :=
  Q.coords.toLinearMap ∘ₗ D.right ∘ₗ B.toLinearMap ∘ₗ D.prod b ∘ₗ
    K.Dir.subtype ∘ₗ Q.axis.toLinearMap

def frontMap (B : Op J) : Slices K.Coords where
  toFun := fun y => front D Q B (axis Q y)
  map_add' := by intros; apply LinearMap.ext; intro; simp [front,axis]
  map_smul' := by intros; apply LinearMap.ext; intro; simp [front,axis]

def alpha : Op J →ₗ[ℝ] Slices K.Coords where
  toFun := frontMap D Q
  map_add' := by
    intros
    apply LinearMap.ext; intro; apply LinearMap.ext; intro
    simp only [frontMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.smul_apply, RingHom.id_apply, front, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      map_add, map_smul]
  map_smul' := by
    intros
    apply LinearMap.ext; intro; apply LinearMap.ext; intro
    simp only [frontMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.smul_apply, RingHom.id_apply, front, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      map_add, map_smul]

def backMap (B : Op J) : Slices K.Coords where
  toFun := fun y => back D Q B (axis Q y)
  map_add' := by intros; apply LinearMap.ext; intro; simp [back,axis]
  map_smul' := by intros; apply LinearMap.ext; intro; simp [back,axis]

def beta : Op J →ₗ[ℝ] Slices K.Coords where
  toFun := backMap D Q
  map_add' := by
    intros
    apply LinearMap.ext; intro; apply LinearMap.ext; intro
    simp only [backMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.smul_apply, RingHom.id_apply, back, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      map_add, map_smul]
  map_smul' := by
    intros
    apply LinearMap.ext; intro; apply LinearMap.ext; intro
    simp only [backMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.smul_apply, RingHom.id_apply, back, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      map_add, map_smul]

end Distinctions.Memory.Derivation
