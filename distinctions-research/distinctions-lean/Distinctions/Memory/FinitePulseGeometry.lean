module

public import Distinctions.Memory.FinitePulse

@[expose] public section

/-!
# The finite-strength correction from the geometry of the carrier

Write v for the unit blank and O for an arbitrary real orthogonal
operation. The outer markers have been removed according to §30. Each
remaining test applies O, the conditional channel of the relative
marker, and the inverse of O, then reads the sharp click at v.
-/

noncomputable section
namespace Distinctions.Memory

open RealInnerProductSpace
open scoped InnerProductSpace

variable {E G Y Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G] [Fintype Ω]

abbrev Tangent (v : E) := (ℝ ∙ v)ᗮ

/-- Projection of the prepared state onto the tangent hyperplane. -/
def transverse {v : E} (hv : ‖v‖ = 1) (x : E) : Tangent v :=
  ⟨x - ⟪v,x⟫ • v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    ring)⟩

/-- The channel in §30 acting on the whole carrier. -/
def extendTangent {v : E} (hv : ‖v‖ = 1) (D : Tangent v →ₗ[ℝ] Tangent v) (x : E) : E :=
  ⟪v,x⟫ • v + (D (transverse hv x) : E)

variable {v : E} (hv : ‖v‖ = 1) (O : E ≃ₗᵢ[ℝ] E)

theorem tangent_inner (D : Tangent v →ₗ[ℝ] Tangent v) (x : E) :
    ⟪x, extendTangent hv D x⟫ = ⟪v,x⟫ ^ 2 + ⟪transverse hv x, D (transverse hv x)⟫ := by
  have hperp : ⟪v, (D (transverse hv x) : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (D (transverse hv x)).property
  change ⟪x, ⟪v,x⟫ • v + (D (transverse hv x) : E)⟫ =
    ⟪v,x⟫ ^ 2 + ⟪x - ⟪v,x⟫ • v, (D (transverse hv x) : E)⟫
  rw [inner_add_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
    hperp, real_inner_comm v x]
  ring

/-- The actual click probability of one operation on the blank. -/
def strength (v : E) (O : E ≃ₗᵢ[ℝ] E) := (1 - ⟪v,O v⟫) / 2

theorem strength_inverse (v : E) : strength v O.symm = strength v O := by
  have h := O.inner_map_map v (O.symm v)
  rw [O.apply_symm_apply, real_inner_comm] at h
  rw [strength, strength, h]

theorem transverse_sq :
    ‖transverse hv (O v)‖ ^ 2 = 4 * strength v O * (1 - strength v O) := by
  change ‖O v - ⟪v,O v⟫ • v‖ ^ 2 = _
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v (O v), O.norm_map,
    norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs, strength]
  ring

def direction := ‖transverse hv (O v)‖⁻¹ • transverse hv (O v)

variable (hl : 0 < strength v O) (hu : strength v O < 1)

include hl hu

theorem transverse_pos : 0 < ‖transverse hv (O v)‖ := by
  have h : 0 < ‖transverse hv (O v)‖ ^ 2 :=
    (transverse_sq hv O).symm ▸ mul_pos (mul_pos (by norm_num) hl) (sub_pos.mpr hu)
  exact lt_of_le_of_ne (norm_nonneg _) (fun he => by rw [← he] at h; norm_num at h)

theorem direction_unit : ‖direction hv O‖ = 1 := by
  have h := transverse_pos hv O hl hu
  rw [direction, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne']

theorem inverse_direction_unit : ‖direction hv O.symm‖ = 1 :=
  direction_unit hv O.symm (by rwa [strength_inverse]) (by rwa [strength_inverse])

theorem split_tangent : transverse hv (O v) = ‖transverse hv (O v)‖ • direction hv O :=
  (smul_inv_smul₀ (transverse_pos hv O hl hu).ne' _).symm

theorem pulse_decomposition :
    O v = (1 - 2 * strength v O) • v +
      (2 * Real.sqrt (strength v O * (1 - strength v O))) • (direction hv O : E) := by
  have he : 2 * Real.sqrt (strength v O * (1 - strength v O)) = ‖transverse hv (O v)‖ := by
    have hsq := transverse_sq hv O
    have h := Real.sq_sqrt (mul_nonneg hl.le (sub_nonneg.mpr hu.le))
    nlinarith [Real.sqrt_nonneg (strength v O * (1 - strength v O)), norm_nonneg (transverse hv (O v))]
  rw [he, ← Submodule.coe_smul, ← split_tangent hv O hl hu,
    show 1 - 2 * strength v O = ⟪v,O v⟫ by unfold strength; ring]
  exact (add_sub_cancel _ _).symm


namespace Carrier

variable (P : Carrier G (Tangent v) Y Ω)

/-- Probability of one pair of opposed pulses, including Bob's outcome. -/
def opposed (y : Y) (b : Ω) (g h : G) :=
  P.p y b / 2 * (1 - ⟪v, O.symm (extendTangent hv (P.D y b (g⁻¹ * h)) (O v))⟫)

/-- Average over the two orders and the two orientations. -/
def distance (y : Y) (b : Ω) (g h : G) :=
  (P.opposed hv O y b g h + P.opposed hv O y b h g +
    P.opposed hv O.symm y b g h + P.opposed hv O.symm y b h g) / 4

theorem opposed_eq (y : Y) (b : Ω) (g h : G) :
    P.opposed hv O y b g h =
      2 * strength v O * (1 - strength v O) * (P.p y b - P.entry (direction hv O) y b g h) := by
  let D := P.D y b (g⁻¹ * h)
  have hi (z : E) : ⟪v, O.symm z⟫ = ⟪O v,z⟫ := by
    rw [← O.inner_map_map v (O.symm z), O.apply_symm_apply]
  have hs : ⟪transverse hv (O v), D (transverse hv (O v))⟫ =
      (4 * strength v O * (1 - strength v O)) * ⟪direction hv O, D (direction hv O)⟫ := by
    rw [split_tangent hv O hl hu, map_smul, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← sq, transverse_sq]
  rw [opposed, hi, tangent_inner, hs, entry]
  unfold D strength
  ring

/-- Equation (3), before division. -/
theorem distance_eq (y : Y) (b : Ω) (g h : G) :
    P.distance hv O y b g h = 2 * strength v O * (1 - strength v O) *
      (P.p y b - P.kernel (direction hv O) (direction hv O.symm) y b g h) := by
  have hl' : 0 < strength v O.symm := by rwa [strength_inverse]
  have hu' : strength v O.symm < 1 := by rwa [strength_inverse]
  rw [distance, P.opposed_eq hv O hl hu, P.opposed_eq hv O hl hu,
    P.opposed_eq hv O.symm hl' hu', P.opposed_eq hv O.symm hl' hu', strength_inverse,
    P.symmetric _ y b h g, P.symmetric _ y b h g, kernel]
  ring

/-- The exact denominator is 4q(1−q), even at a single nonzero strength. -/
theorem exact_strength (y : Y) (b : Ω) (g h : G) :
    P.distance hv O y b g h / (4 * strength v O * (1 - strength v O)) =
      (P.p y b - P.kernel (direction hv O) (direction hv O.symm) y b g h) / 2 := by
  rw [P.distance_eq hv O hl hu, div_eq_iff
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hl) (sub_pos.mpr hu)).ne']
  ring

/-- Both ordinary binary probabilities can now be recovered from measured
rates, by the calibrated identification of the corrected rate with minus. -/
def remote (hl : 0 < strength v O) (hu : strength v O < 1) (g : Fin 2 → G) :=
  (P.kernels (direction_unit hv O hl hu) (inverse_direction_unit hv O hl hu)).family 1 g

theorem remote_mass (g : Fin 2 → G) (y : Y) (b : Ω) :
    ((P.remote hv O hl hu g).data y).mass b = P.p y b :=
  P.kernel_diagonal (direction_unit hv O hl hu) (inverse_direction_unit hv O hl hu) _ _ _

theorem remote_minus (g : Fin 2 → G) (y : Y) (b : Ω) (x : Fin 2) :
    ((P.remote hv O hl hu g).data y).minus x b =
      P.distance hv O y b 1 (g x) / (4 * strength v O * (1 - strength v O)) := by
  rw [Probe.Remote.minus, P.remote_mass hv O hl hu, P.exact_strength hv O hl hu]
  rfl

theorem distance_range (y : Y) (b : Ω) (g h : G) :
    P.distance hv O y b g h ∈ Set.Icc 0 (4 * strength v O * (1 - strength v O) * P.p y b) := by
  let R := ((P.kernels (direction_unit hv O hl hu)
    (inverse_direction_unit hv O hl hu)).family g (fun _ => h)).data y
  have hmass : R.mass b = P.p y b :=
    P.kernel_diagonal (direction_unit hv O hl hu) (inverse_direction_unit hv O hl hu) _ _ _
  have he : |P.kernel (direction hv O) (direction hv O.symm) y b g h| ≤ P.p y b :=
    (R.abs_m_le 0 b).trans_eq hmass
  have hp := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hl) (sub_pos.mpr hu)
  rw [P.distance_eq hv O hl hu]
  refine ⟨mul_nonneg hp.le (sub_nonneg.mpr (abs_le.mp he).2), ?_⟩
  have hc := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hp.le
  linarith only [hc]

end Carrier

end Distinctions.Memory
