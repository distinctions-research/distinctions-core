module

public import Distinctions.Observer.SustainSlotMean
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.Star.Module
public import Mathlib.Data.Real.Star
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The finite bias bound

Trace orthogonality of different marks gives squared length 1/n. Apply
positivity to the error after subtracting a real multiple of the readout.
The readout may involve every slot at once.
-/

namespace Distinctions.Observer.SustainSlot.Line

variable {n : ℕ} {K A : Type*} [Field K] [Ring A] [Algebra ℝ A]
  (L : Line n K A) (τ : A →ₗ[ℝ] ℝ)

def Orthonormal : Prop :=
  ∀ u v, τ (L.mark u * L.mark v) = if u = v then 1 else 0

theorem overlap_mean (ortho : L.Orthonormal τ) (v : Slot n) :
    τ (L.mark v * L.mean v) = (n : ℝ)⁻¹ := by
  have same (i : Fin n) : v = site (stripe v) i ↔ i = v.1 := by
    constructor
    · exact fun e => (congrArg Prod.fst e).symm
    · rintro rfl
      exact (site_stripe _).symm
  rw [mean, total, mul_smul_comm, map_smul, Finset.mul_sum, map_sum]
  unfold Orthonormal at ortho
  simp [ortho, same, smul_eq_mul]

variable [StarRing A] [StarModule ℝ A]

theorem mean_self_adjoint (self : ∀ v, star (L.mark v) = L.mark v) (v : Slot n) :
    star (L.mean v) = L.mean v := by
  simp only [mean, total, star_smul, star_trivial, star_sum, self]

variable (cycle : ∀ a b, τ (a*b) = τ (b*a))

include cycle in
theorem test_bound (positive : ∀ B, 0 ≤ τ (star B * B)) {P H : A}
    (p : star P = P) (h : star H = H) (cap : τ (H * H) ≤ 1) :
    τ (P * H) ^ 2 ≤ τ (P * P) := by
  let a := τ (P * H)
  have pos := positive (P - a • H)
  rw [star_sub, p, star_smul, star_trivial, h, sub_mul, mul_sub, mul_sub, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm, map_sub, map_sub, map_sub, map_smul,
    map_smul, map_smul, map_smul, cycle H P] at pos
  simp only [smul_eq_mul] at pos
  have upper := mul_le_mul_of_nonneg_left cap (sq_nonneg a)
  unfold a at pos upper
  nlinarith

variable [CharZero K] [Algebra K A]

include cycle

omit [StarRing A] [StarModule ℝ A] in
theorem mean_square (all : L.active) (ortho : L.Orthonormal τ) (v : Slot n) :
    τ (L.mean v * L.mean v) = (n : ℝ)⁻¹ := by
  rw [(L.projection τ cycle all v).2 _ (L.fixed_mean _), L.overlap_mean τ ortho]

/-- Under a faithful positive pairing the fixed representative is unique. -/
theorem unique_mean (all : L.active) (self : ∀ v, star (L.mark v) = L.mark v)
    (faithful : ∀ B, τ (star B * B) = 0 → B = 0)
    (v : Slot n) (P : A) (p : star P = P) (f : L.Fixed P)
    (same : ∀ H, L.Fixed H → τ (P * H) = τ (L.mark v * H)) : P = L.mean v := by
  have fix : L.Fixed (P - L.mean v) :=
    fun k => (f k).sub_left (L.fixed_mean v k)
  apply sub_eq_zero.mp
  apply faithful
  rw [star_sub, p, L.mean_self_adjoint self, sub_mul, map_sub, same _ fix,
    (L.projection τ cycle all v).2 _ fix, sub_self]

/-- This applies to every fixed, self-adjoint test of mean square at most one. -/
theorem bias_bound (all : L.active) (ortho : L.Orthonormal τ)
    (self : ∀ v, star (L.mark v) = L.mark v) (positive : ∀ B, 0 ≤ τ (star B * B))
    (v : Slot n) (H : A) (h : L.Fixed H) (adj : star H = H) (cap : τ (H * H) ≤ 1) :
    τ (L.mark v * H) ^ 2 ≤ (n : ℝ)⁻¹ := by
  rw [← (L.projection τ cycle all v).2 _ h, ← L.mean_square τ cycle all ortho v]
  exact test_bound τ cycle positive (L.mean_self_adjoint self v) adj cap

/-- Exceeding the bound certifies a trivial relative phase on some pair. -/
theorem completed_pair (ortho : L.Orthonormal τ)
    (self : ∀ v, star (L.mark v) = L.mark v) (positive : ∀ B, 0 ≤ τ (star B * B))
    (v : Slot n) (H : A) (h : L.Fixed H) (adj : star H = H) (cap : τ (H * H) ≤ 1)
    (advantage : (n : ℝ)⁻¹ < τ (L.mark v * H) ^ 2) :
    ∃ k b, L.phase k b = 1 := by
  by_contra! none
  exact (not_le.mpr advantage) (L.bias_bound τ cycle none ortho self positive v H h adj cap)

end Distinctions.Observer.SustainSlot.Line
