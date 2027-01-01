module

public import Distinctions.Memory.FinitePulseSource

@[expose] public section

/-!
# Derivation of the sparse word laws from physical plane rotations

Only the action of the rotation on the blank, and of the inverse on
the blank, is needed. After boundary removal a two-slot experiment is
a rotation, an affine conditional channel, and another rotation. We
derive both trigonometric calibrations used in the word theorem.
-/

noncomputable section
namespace Distinctions.Memory

open RealInnerProductSpace SecondVariation

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]
  {v : E} {n : ℕ}

structure PlanePulses (v : E) where
  blank : ‖v‖ = 1
  turn : Tangent v → ℝ → E ≃ₗᵢ[ℝ] E
  forward : ∀ w t, turn w t v =
    Real.cos (t * ‖w‖) • v + sineFactor ‖w‖ t • (w : E)
  backward : ∀ w t, (turn w t).symm v =
    Real.cos (t * ‖w‖) • v - sineFactor ‖w‖ t • (w : E)

namespace PlanePulses

variable (R : PlanePulses v)

theorem one (p : ℝ) (u : Tangent v) (t : ℝ) :
    p / 2 * (1 - ⟪v, R.turn u t v⟫) = single p ‖u‖ t := by
  have he : ⟪v,(u : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property
  rw [single, R.forward, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, R.blank]
  ring

theorem two (T : PoleMap v) (p : ℝ) (u w : Tangent v) (t : ℝ) :
    p / 2 * (1 - ⟪v, R.turn u t (T.act (R.turn w t v))⟫) =
      pair p ‖u‖ ‖w‖ ⟪u, T.tangent R.blank w⟫ t := by
  have hi (z : E) : ⟪v, R.turn u t z⟫ = ⟪(R.turn u t).symm v,z⟫ := by
    rw [← (R.turn u t).inner_map_map ((R.turn u t).symm v) z,
      LinearIsometryEquiv.apply_symm_apply]
  have he : ⟪(u : E),v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.property
  have hf : ⟪v,T.linear w⟫ = 0 := by
    rw [T.axial R.blank]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  rw [hi, R.backward, R.forward, T.act_eq R.blank, map_add, map_smul, map_smul, T.fixed R.blank]
  change _ = pair p ‖u‖ ‖w‖ ⟪(u : E), T.linear w⟫ t
  simp only [pair, inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    he, hf, real_inner_self_eq_norm_sq, R.blank]
  ring

/-- Restricting the full click function by setting all unused times to
zero implements precisely the one- and two-slot boundary experiments. -/
structure Word (R : PlanePulses v) (p : ℝ) (T : G → PoleMap v)
    (g : Fin n → G) (w : Fin n → Tangent v) where
  Q : (Fin n → ℝ) → ℝ
  nonneg : ∀ x, 0 ≤ Q x
  dark : Q 0 = 0
  diff : Differentiable ℝ Q
  twice : DifferentiableAt ℝ (fderiv ℝ Q) 0
  single_slot : ∀ i (t : ℝ), Q (t • slot i) = p / 2 * (1 - ⟪v,R.turn (w i) t v⟫)
  pair_slots : ∀ i j, i < j → ∀ t : ℝ, Q (t • (slot i + slot j)) =
    p / 2 * (1 - ⟪v,R.turn (w i) t ((T ((g i)⁻¹ * g j)).act (R.turn (w j) t v))⟫)

variable {R} {p : ℝ} {T : G → PoleMap v} {g : Fin n → G} {w : Fin n → Tangent v}

def Word.experiment (A : Word R p T g w) :
    Experiment p (fun a => (T a).tangent R.blank) g w where
  Q := A.Q
  nonneg := A.nonneg
  dark := A.dark
  diff := A.diff
  twice := A.twice
  one i t := (A.single_slot i t).trans (R.one _ _ _)
  two i j h t := (A.pair_slots i j h t).trans (R.two _ _ _ _ _)

theorem law (hp : 0 < p) (hid : ∀ x, (T 1).act x = x)
    (tests : ∀ (n : ℕ) (g : Fin n → G) (w : Fin n → Tangent v), Word R p T g w) :
    WordLaw p (fun a => (T a).tangent R.blank) := by
  refine SecondVariation.word_law hp ?_ (fun n g w => (tests n g w).experiment)
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact ((T 1).act_eq R.blank x).symm.trans (hid x)

end PlanePulses


/-- This constructor supplies the full finite-pulse source from the affine
channels and physical rotation experiments. -/
def PlanePulses.source {Y Ω : Type} [Fintype Ω] (R : PlanePulses v)
    (weight : Y → Ω → ℝ) (channel : Y → Ω → G → PoleMap v)
    (hp : ∀ y b, 0 ≤ weight y b) (hn : ∀ y, ∑ b, weight y b = 1)
    (hid : ∀ y b, 0 < weight y b → ∀ x, (channel y b 1).act x = x)
    (hcommon : ∀ y z a x, ‖x‖ ≤ 1 →
      (∑ b, weight y b • (channel y b a).act x) = ∑ b, weight z b • (channel z b a).act x)
    (tests : ∀ y b, 0 < weight y b → ∀ (n : ℕ) (g : Fin n → G) (w : Fin n → Tangent v),
      PlanePulses.Word R (weight y b) (channel y b) g w) :
    BallExperiment v G Y Ω where
  blank := R.blank
  weight := weight
  nonnegative := hp
  normalized := hn
  channel := channel
  identity := hid
  nonsignalling := hcommon
  test y b h n g w := (tests y b h n g w).experiment

end Distinctions.Memory
