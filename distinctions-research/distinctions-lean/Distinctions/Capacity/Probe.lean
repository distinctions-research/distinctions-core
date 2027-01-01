module

public import Distinctions.Capacity.Evolution

@[expose] public section

/-!
# Signed capacity calibration by an auxiliary positive probe

Gravity Branch Note §2. The absolute response defines a new experiment.
Both the input volume and the reference capacity are normalized before
computing the entropy rate. Disconnected support is treated separately
by Balanced.dissipation_zero_iff.
-/
noncomputable section
namespace Distinctions.Capacity
open Filter Topology

variable {ι : Type*} [Fintype ι] {T : ι → ι → ℝ} {p μ : ι → ℝ}

theorem Balanced.stays_positive (h : Balanced T μ) (hr : Rates T)
    (hp : Positive p) {t : ℝ} (ht : 0 ≤ t) : Positive (evolve T t p) := by
  have he : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, a * μ i ≤ p i := by
    refine Filter.eventually_all.mpr fun i => ?_
    have ha : Tendsto (fun a : ℝ => a * μ i) (𝓝[>] 0) (𝓝 (0 * μ i)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    exact ha.eventually_le_const (by simpa using hp i)
  obtain ⟨a,ha,ha'⟩ := (eventually_mem_nhdsWithin.and he).exists
  intro i
  have hl := hr.forward (p:=p - a • μ) (fun j => sub_nonneg.mpr (ha' j)) ht i
  rw [map_sub,map_smul,h.fixed,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hl
  exact lt_of_lt_of_le (mul_pos ha (h.pos i)) (sub_nonneg.mp hl)

theorem Balanced.evolve_entropy (h : Balanced T μ) (hr : Rates T)
    (hp : Positive p) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => entropy μ (evolve T s p))
      (-dissipation T μ (evolve T t p)) t :=
  h.entropy_deriv (h.stays_positive hr hp ht) (evolve_deriv T p t)

def auxiliary (T : ι → ι → ℝ) (i j : ι) := |T i j|

/-- The zero rate tests proportionality of the two unnormalized profiles. -/
theorem calibration [Nonempty ι] (h : Balanced T μ) (hp : Positive p)
    (hc : Connected (Active T)) :
    let m := h.pos.law.mass
    let j := hp.law.mass
    let r := dissipation (auxiliary T) m j
    HasDerivAt (fun s => entropy m (evolve (auxiliary T) s j)) (-r) 0 ∧
      0 ≤ r ∧ (r = 0 ↔ ∃ c : ℝ, 0 < c ∧ ∀ i, p i = c * μ i) := by
  have hr : Rates (auxiliary T) := fun _ _ _ => abs_nonneg _
  have hm : Balanced (auxiliary T) h.pos.law.mass := h.normalized.absolute
  have he : Active (auxiliary T) = Active T := by
    funext i j
    simp [Active,auxiliary]
  have hc' : Connected (Active (auxiliary T)) := he.symm ▸ hc
  refine ⟨?_,dissipation_nonneg hr hm.pos hp.law_pos,?_⟩
  · simpa using hm.evolve_entropy hr hp.law_pos (le_refl (0:ℝ))
  · exact (hm.dissipation_law hr hp.law_pos hc').trans
      (eq_comm.trans (h.pos.law_eq_iff hp))

end Distinctions.Capacity
