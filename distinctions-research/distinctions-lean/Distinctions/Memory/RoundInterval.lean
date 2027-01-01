module

public import Distinctions.Memory.RoundBoundary

@[expose] public section

/-!
# Interval case

When the normalization plane is a line, its operational boundary has
two components. Reflection in the midpoint of the radial endpoints
is an automorphism of the body. Invariance under body automorphisms
then equates the two endpoint energies without a connectedness premise.
-/

noncomputable section
namespace Distinctions.Memory
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {K : Body V} {m : V}

namespace Body

theorem line_bounds (hc : IsCompact K.K) (hm : K.Full m) {v : K.Dir} (hv : v ≠ 0) (t : ℝ) :
    K.plane m (t • v) ∈ K.K ↔ -K.reach m (-v) ≤ t ∧ t ≤ K.reach m v := by
  have hp := gauge_strict hc hm hv
  have hn := gauge_strict hc hm (neg_ne_zero.mpr hv)
  have hiff := gauge_le_one_iff_mem_closure (section_convex (K:=K) (m:=m))
    hm.section_nhds (x:=t • v)
  rw [(section_compact hc).isClosed.closure_eq] at hiff
  change t • v ∈ K.sectionAt m ↔ _
  rw [← hiff,reach,reach]
  rcases le_total 0 t with ht|ht
  · rw [gauge_smul_of_nonneg ht,smul_eq_mul,← one_div (gauge _ v),le_div_iff₀ hp]
    exact (and_iff_right (le_trans (neg_nonpos.mpr (inv_pos.mpr hn).le) ht)).symm
  · rw [← neg_smul_neg t v,gauge_smul_of_nonneg (neg_nonneg.mpr ht),smul_eq_mul,
      neg_le,← one_div (gauge _ (-v)),le_div_iff₀ hn]
    exact (and_iff_left (ht.trans (inv_pos.mpr hp).le)).symm

omit [FiniteDimensional ℝ V] in
private theorem line_coords (hd : finrank ℝ K.Dir = 1) {v : K.Dir}
    (hv : v ≠ 0) (w : K.Dir) : ∃ t : ℝ, t • v = w := by
  apply Submodule.mem_span_singleton.mp
  rw [(finrank_eq_one_iff_of_nonzero v hv).mp hd]
  trivial

omit [FiniteDimensional ℝ V] in
theorem endpoint_smul {t : ℝ} (ht : 0 < t) (v : K.Dir) :
    K.endpoint m (t • v) = K.endpoint m v := by
  rw [endpoint,endpoint,reach,reach,gauge_smul_of_nonneg ht.le,smul_eq_mul,mul_inv_rev,
    smul_smul,mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]

omit [FiniteDimensional ℝ V] in
theorem either_endpoint (hd : finrank ℝ K.Dir = 1) {v w : K.Dir} (hv : v ≠ 0) (hw : w ≠ 0) :
    K.endpoint m w = K.endpoint m v ∨ K.endpoint m w = K.endpoint m (-v) := by
  obtain ⟨t,rfl⟩ := line_coords hd hv w
  rcases lt_trichotomy 0 t with hp|h|hn
  · exact Or.inl (endpoint_smul hp v)
  · exact False.elim (hw (by rw [← h,zero_smul]))
  · exact Or.inr (by rw [← neg_smul_neg t v,endpoint_smul (neg_pos.mpr hn)])

theorem reverse_interval (hc : IsCompact K.K) (hm : K.Full m)
    (hd : finrank ℝ K.Dir = 1) {v : K.Dir} (hv : v ≠ 0) :
    ∃ C : Gate K, C.U (K.endpoint m v) = K.endpoint m (-v) := by
  let x := K.endpoint m v
  let y := K.endpoint m (-v)
  let L : V →ₗ[ℝ] V := K.u.smulRight (x+y) - LinearMap.id
  have hx : K.u x = 1 := plane_norm hm.1 _
  have hy : K.u y = 1 := plane_norm hm.1 _
  have he (z : V) : L z = K.u z • (x+y) - z := rfl
  have hi : Function.Involutive L := by
    intro z
    have hu : K.u (L z) = K.u z := by
      rw [he,map_sub,map_smul,map_add,hx,hy,smul_eq_mul]
      ring
    rw [he,hu,he,sub_sub_cancel]
  have hvalid {z : V} (hz : z ∈ K.K) : L z ∈ K.K := by
    rw [he,K.normed hz,one_smul]
    obtain ⟨w,rfl⟩ := normalized_plane hm.1 (K.normed hz)
    obtain ⟨t,rfl⟩ := line_coords hd hv w
    have hb := (line_bounds hc hm hv t).mp hz
    have hr : x+y - K.plane m (t • v) =
        K.plane m ((K.reach m v - K.reach m (-v) - t) • v) := by
      change m + K.reach m v • (v:V) + (m + K.reach m (-v) • (-(v:V))) -
        (m + t • (v:V)) = m + (K.reach m v - K.reach m (-v) - t) • (v:V)
      rw [smul_neg,sub_smul,sub_smul]
      abel
    rw [hr,line_bounds hc hm hv]
    constructor <;> linarith only [hb]
  refine ⟨⟨LinearEquiv.ofInvolutive L hi,hvalid,hvalid⟩,?_⟩
  change L x = y
  rw [he,hx,one_smul,add_sub_cancel_left]

end Body

namespace InvariantForm
variable (F : InvariantForm K)

theorem interval (hc : IsCompact K.K) (hm : K.Full m) (hd : finrank ℝ K.Dir = 1) :
    ∃ r, K.K = {x | K.u x = 1 ∧ F.q x ≤ r} := by
  haveI := Module.nontrivial_of_finrank_pos (R:=ℝ) (M:=K.Dir) (by omega)
  obtain ⟨v,hv⟩ := exists_ne (0:K.Dir)
  obtain ⟨C,hC⟩ := Body.reverse_interval hc hm hd hv
  have heq := F.fixed C (K.endpoint m v)
  rw [hC] at heq
  refine ⟨_,F.of_endpoint_constant hc hm (F.strict_inside hc hm hv rfl heq) ?_⟩
  intro w hw
  rcases Body.either_endpoint (m:=m) hd hv hw with h|h
  · rw [h]
  · rw [h,heq]

end InvariantForm
end Distinctions.Memory
