module

public import Distinctions.Observer.LocalRepair
public import Distinctions.Observer.RotationSum

@[expose] public section

/-!
# The active input as a difference under two reflections

Reflect the reverse stroke in the first question. The rotation sends this
vector back to the reverse stroke, so the active input is half their
difference. This identity holds on the whole negative sector, including
vectors that never hit, and requires no choice of rotation planes.
-/

noncomputable section

namespace Distinctions.Observer.Reflections

open PreservedTest LocalRepair RotationSum

variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Change the sign of the positive sector. -/
def mirror (P : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := LinearMap.id - (2 : ℝ) • P

/-- Reflect in the first test, then the second. -/
def rotation (P J : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := mirror J ∘ₗ mirror P

variable {P J : E →ₗ[ℝ] E} {U V : F →ₗ[ℝ] F}

theorem mirror_apply (P : E →ₗ[ℝ] E) (x : E) : mirror P x = x - (2 : ℝ) • P x := rfl

theorem mirror_positive (hp : Sharp P) (x : E) : P (mirror P x) = -P x := by
  rw [mirror_apply, map_sub, map_smul, hp.idem, two_smul]
  abel

theorem mirror_twice (hp : Sharp P) (x : E) : mirror P (mirror P x) = x := by
  rw [mirror_apply, mirror_positive hp, mirror_apply, smul_neg, sub_neg_eq_add, sub_add_cancel]

theorem mirror_norm (hp : Sharp P) (x : E) : ‖mirror P x‖ = ‖x‖ := by
  have he := hp.split (mirror P x)
  rw [mirror_positive hp, norm_neg,
    show mirror P x - -P x = x - P x by rw [mirror_apply, two_smul]; abel, hp.split] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.symm

theorem rotation_norm (hp : Sharp P) (hj : Sharp J) (x : E) : ‖rotation P J x‖ = ‖x‖ := by
  rw [rotation, LinearMap.comp_apply, mirror_norm hj, mirror_norm hp]

theorem mirror_defect (K : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] E) (U : F →ₗ[ℝ] F) (x : E) :
    ‖K (mirror P x) - mirror U (K x)‖ = 2 * ‖K (P x) - U (K x)‖ := by
  rw [mirror_apply, mirror_apply, map_sub, map_smul,
    sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_sub_rev]

/-- Each reflection costs twice its projection defect. -/
theorem rotation_defect (hp : Sharp P) (hv : Sharp V) (K : E →ₗ[ℝ] F)
    {b : ℝ} (hP : ∀ v, ‖K (P v) - U (K v)‖ ≤ b * ‖v‖)
    (hJ : ∀ v, ‖K (J v) - V (K v)‖ ≤ b * ‖v‖) (x : E) :
    ‖K (rotation P J x) - rotation U V (K x)‖ ≤ 4 * b * ‖x‖ := by
  rw [rotation, rotation, LinearMap.comp_apply, LinearMap.comp_apply,
    ← sub_add_sub_cancel _ (mirror V (K (mirror P x))) _]
  refine (norm_add_le _ _).trans ?_
  rw [mirror_defect, ← map_sub, mirror_norm hv, mirror_defect]
  have hj := hJ (mirror P x)
  rw [mirror_norm hp] at hj
  linarith only [hj, hP x]

/-- Wrong-sector probabilities for a possibly partial output map. -/
structure Certain (K : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] E) (U : F →ₗ[ℝ] F) (ε : ℝ) : Prop where
  yes : ∀ v, P v = v → ‖K v - U (K v)‖ ^ 2 ≤ ε * ‖v‖ ^ 2
  no : ∀ v, P v = 0 → ‖U (K v)‖ ^ 2 ≤ ε * ‖v‖ ^ 2

/-- The two error vectors lie in complementary output sectors. -/
theorem projection_defect (hp : Sharp P) (hu : Sharp U) (K : E →ₗ[ℝ] F)
    {ε : ℝ} (he : 0 ≤ ε) (h : Certain K P U ε) (v : E) :
    ‖K (P v) - U (K v)‖ ≤ √ε * ‖v‖ := by
  have hs := hu.split (K (P v) - U (K v))
  rw [map_sub, hu.idem,
    show K (P v) - U (K v) - (U (K (P v)) - U (K v)) = K (P v) - U (K (P v)) by abel,
    norm_sub_rev (U (K (P v))), ← map_sub, ← map_sub] at hs
  have hno := h.no (v - P v) (by rw [map_sub, hp.idem, sub_self])
  have hyes := h.yes (P v) (hp.idem v)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt he, ← hs, add_comm]
  exact (add_le_add hyes hno).trans_eq (by rw [← mul_add, hp.split])

variable (P : E →ₗ[ℝ] E) (S : E ≃ₗᵢ[ℝ] E)

/-- Half the reflection of the reverse stroke. -/
def halfReverse (x : E) : E := (1 / 2 : ℝ) • mirror P (S.symm x)

theorem halfReverse_norm (hp : Sharp P) (x : E) : ‖halfReverse P S x‖ = ‖x‖ / 2 := by
  rw [halfReverse, norm_smul, Real.norm_of_nonneg (by positivity), mirror_norm hp,
    S.symm.norm_map]
  ring

theorem rotate_halfReverse (hp : Sharp P) {x : E} (hx : P x = 0) :
    rotation P (nextTest P S) (halfReverse P S x) = (1 / 2 : ℝ) • S.symm x := by
  rw [halfReverse, map_smul, rotation, LinearMap.comp_apply, mirror_twice hp,
    mirror_apply, next_apply, S.apply_symm_apply, hx, map_zero, smul_zero, sub_zero]

variable {c : ℝ} (stroke : ∀ t, S t + S.symm t = (2*c) • t)

include stroke in
theorem active_difference (hp : Sharp P) {x : E} (hx : P x = 0) :
    P (S x) = halfReverse P S x - rotation P (nextTest P S) (halfReverse P S x) := by
  rw [rotate_halfReverse P S hp hx, halfReverse, ← smul_sub, mirror_apply,
    opposite P S stroke hx, smul_neg, sub_neg_eq_add, add_sub_cancel_left, smul_smul]
  norm_num

include stroke in
/-- On the active input the grouped error costs only one defect per power. -/
theorem active_commutator (hp : Sharp P) {x : E} (hx : P x = 0)
    (T : F →ₗ[ℝ] F) (hT : ∀ v, ‖T v‖ = ‖v‖) (K : E →ₗ[ℝ] F)
    {a : ℝ} (ha : 0 ≤ a)
    (hK : ∀ v, ‖K (rotation P (nextTest P S) v) - T (K v)‖ ≤ a * ‖v‖) (M : ℕ) :
    ‖K (W (rotation P (nextTest P S)) M (P (S x))) - W T M (K (P (S x)))‖ ≤
      (M : ℝ) * a * ‖x‖ := by
  rw [active_difference P S stroke hp hx]
  refine (commutator_two _ T K (rotation_norm hp (next_sharp P S hp)) hT ha hK M _).trans_eq ?_
  rw [halfReverse_norm P S hp]
  ring

include stroke in
/-- The exact remainder is an average starting at power zero of the reverse stroke. -/
theorem active_average (hp : Sharp P) {x : E} (hx : P x = 0) (M : ℕ) :
    W (rotation P (nextTest P S)) M (P (S x)) = S.symm x -
      (1 / ((M : ℝ) + 1)) • ∑ i ∈ Finset.range (M + 1),
        (rotation P (nextTest P S) ^ i) (S.symm x) := by
  rw [active_difference P S stroke hp hx, W_sub]
  simp_rw [pow_succ, Module.End.mul_apply, rotate_halfReverse P S hp hx, map_smul]
  rw [← Finset.smul_sum, smul_sub, smul_smul,
    smul_comm (2 : ℝ) (1 / ((M : ℝ) + 1)), smul_smul (2 : ℝ) (1 / 2 : ℝ)]
  norm_num

include stroke in
/-- The two certain-answer estimates give the grouped bound directly. -/
theorem grouped (hp : Sharp P) (hu : Sharp U) (hv : Sharp V) {x : E} (hx : P x = 0)
    (K : E →ₗ[ℝ] F) {ε : ℝ} (he : 0 ≤ ε)
    (hP : Certain K P U ε) (hJ : Certain K (nextTest P S) V ε) (M : ℕ) :
    ‖K (W (rotation P (nextTest P S)) M (P (S x))) -
      W (rotation U V) M (K (P (S x)))‖ ≤ 4 * (M : ℝ) * √ε * ‖x‖ := by
  have hK := rotation_defect hp hv K (projection_defect hp hu K he hP)
    (projection_defect (next_sharp P S hp) hv K he hJ)
  refine (active_commutator P S stroke hp hx _ (rotation_norm hu hv) K
    (a := 4 * √ε) (by positivity) hK M).trans_eq ?_
  ring

end Distinctions.Observer.Reflections
