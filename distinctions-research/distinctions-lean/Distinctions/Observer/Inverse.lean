module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Order.Archimedean

@[expose] public section

/-!
# Two inverse problems

The hypotheses concern already reconstructed actions and normalized
measurements. The physical experiments supplying them are separate.
-/
noncomputable section
namespace Distinctions.Observer.Inverse
open Filter Topology

def Independent (t s : ℝ) : Prop :=
  ∀ a b : ℤ, a • t = b • s → a = 0 ∧ b = 0

/-- The codomain can encode composition using additive notation. -/
theorem two_times {G : Type*} [AddMonoid G] [TopologicalSpace G] [T2Space G]
    {t s : ℝ} (h : Independent t s) {F H : ℝ →+ G} (hf : Continuous F)
    (hh : Continuous H) (ht : F t = H t) (hs : F s = H s) : F = H := by
  let S := F.eqLocus H
  have ht' : t ∈ S := ht
  have hs' : s ∈ S := hs
  rcases S.dense_or_cyclic with hd | ⟨x,hx⟩
  · have hc : IsClosed (S : Set ℝ) := isClosed_eq hf hh
    have hu : (S : Set ℝ) = Set.univ := hc.closure_eq.symm.trans hd.closure_eq
    ext r
    exact (show r ∈ (S : Set ℝ) by rw [hu]; exact Set.mem_univ r)
  · rw [hx] at ht' hs'
    obtain ⟨a,ha⟩ := AddSubgroup.mem_closure_singleton.mp ht'
    obtain ⟨b,hb⟩ := AddSubgroup.mem_closure_singleton.mp hs'
    have hz := h b a (by rw [← ha, ← hb,smul_comm])
    have ht0 : t = 0 := by simpa [hz.2] using ha.symm
    have h10 := (h 1 0 (by simp [ht0])).1
    norm_num at h10

section Residual
variable {E : Type*} [NormedAddCommGroup E] (P R : E → E)

def measure (x : E) := x + R x
def improve (y x : E) := P (y - R x)

/-- The residual only needs a bound between admissible parameters. -/
structure Calibration (S : Set E) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  strict : c < 1
  inside : ∀ x, P x ∈ S
  fixed : ∀ x ∈ S, P x = x
  project : ∀ x y, dist (P x) (P y) ≤ dist x y
  residual : ∀ x ∈ S, ∀ y ∈ S, dist (R x) (R y) ≤ c * dist x y

namespace Calibration
variable {P R} {S : Set E} {c : ℝ} (h : Calibration P R S c)

include h in
theorem step {x z : E} (hx : x ∈ S) (hz : z ∈ S) (d : E) :
    dist (improve P R d z) x ≤ dist d (measure R x) + c * dist z x := by
  have he : P (measure R x - R x) = x := by simp [measure,h.fixed _ hx]
  unfold improve
  calc
    _ = dist (P (d - R z)) (P (measure R x - R x)) := by rw [he]
    _ ≤ _ := (h.project _ _).trans ((dist_sub_sub_le _ _ _ _).trans
      (add_le_add_left (h.residual z hz x hx) _))

include h in
theorem stability {x z : E} (hx : x ∈ S) (hz : z ∈ S) :
    (1-c)*dist z x ≤ dist (measure R z) (measure R x) := by
  have he : improve P R (measure R z) z = z := by simp [improve,measure,h.fixed _ hz]
  have hs := h.step hx hz (measure R z)
  rw [he] at hs
  linarith

include h in
theorem unique : Set.InjOn (measure R) S := by
  intro x hx z hz he
  have hh := h.stability hz hx
  rw [he,dist_self] at hh
  exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hh
    (sub_pos.mpr h.strict)) dist_nonneg)

include h in
theorem error {x z : E} (hx : x ∈ S) (hz : z ∈ S) (d : E) (n : ℕ) :
    dist ((improve P R d)^[n] z) x ≤ c^n * dist z x + dist d (measure R x)/(1-c) := by
  let e := dist d (measure R x)/(1-c)
  have he : e*(1-c) = dist d (measure R x) := div_mul_cancel₀ _ (sub_pos.mpr h.strict).ne'
  have hi (i : ℕ) : (improve P R d)^[i] z ∈ S := by
    cases i
    · exact hz
    · rw [Function.iterate_succ_apply']; exact h.inside _
  change _ ≤ _ + e
  induction n with
  | zero =>
    simp [e,div_nonneg dist_nonneg (sub_pos.mpr h.strict).le]
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    apply (h.step hx (hi n) d).trans
    have hm := mul_le_mul_of_nonneg_left ih h.nonneg
    nlinarith only [he,hm]

include h in
theorem recover {x z : E} (hx : x ∈ S) (hz : z ∈ S) :
    Tendsto (fun n : ℕ => (improve P R (measure R x))^[n] z) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h.nonneg h.strict).mul_const (dist z x)
  rw [zero_mul] at ht
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro n
  simpa using h.error hx hz (measure R x) n

end Calibration
end Residual
end Distinctions.Observer.Inverse
