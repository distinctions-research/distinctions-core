module

public import Distinctions.Memory.MetricForm
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

@[expose] public section

/-!
# Radial coordinates inside the normalization plane

A state of full support is an interior point after centering in the
normalization kernel. Every nonzero direction has a continuous radial
endpoint, obtained using the convex gauge of the translated state set.
-/

noncomputable section
namespace Distinctions.Memory.Body
open Filter Topology Set
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : Body V} {m : V}

abbrev Dir (K : Body V) := LinearMap.ker K.u

def plane (K : Body V) (m : V) (z : K.Dir) := m + (z : V)

def sectionAt (K : Body V) (m : V) : Set K.Dir := K.plane m ⁻¹' K.K

theorem plane_continuous : Continuous (K.plane m) :=
  continuous_const.add continuous_subtype_val

theorem plane_norm (hm : m ∈ K.K) (z : K.Dir) : K.u (K.plane m z) = 1 := by
  rw [plane,map_add,K.normed hm,LinearMap.mem_ker.mp z.property,add_zero]

theorem normalized_plane (hm : m ∈ K.K) {x : V} (hx : K.u x = 1) :
    ∃ z : K.Dir, K.plane m z = x := by
  refine ⟨⟨x-m, LinearMap.mem_ker.mpr ?_⟩,show m + (x-m) = x by abel⟩
  rw [map_sub,hx,K.normed hm,sub_self]

theorem plane_combo {a b : ℝ} (x y : K.Dir) (h : a+b = 1) :
    K.plane m (a • x + b • y) = a • K.plane m x + b • K.plane m y := by
  change m + (a • (x:V) + b • (y:V)) = a • (m + (x:V)) + b • (m + (y:V))
  rw [smul_add,smul_add,add_add_add_comm (a • m),← add_smul,h,one_smul]

theorem section_convex : Convex ℝ (K.sectionAt m) := by
  intro x hx y hy a b ha hb he
  change K.plane m _ ∈ K.K
  rw [plane_combo x y he]
  exact K.convex hx hy ha hb he

theorem section_spans (hm : m ∈ K.K) : Submodule.span ℝ (K.sectionAt m) = ⊤ := by
  let P : V →ₗ[ℝ] K.Dir := (LinearMap.id - K.u.smulRight m).codRestrict _ (by
    intro x
    change K.u (x - K.u x • m) = 0
    rw [map_sub,map_smul,smul_eq_mul,K.normed hm,mul_one,sub_self])
  have hP : Function.Surjective P := by
    intro z
    refine ⟨z,Subtype.ext ?_⟩
    change (z:V) - K.u z • m = (z:V)
    rw [LinearMap.mem_ker.mp z.property,zero_smul,sub_zero]
  have him : P '' K.K ⊆ K.sectionAt m := by
    rintro _ ⟨x,hx,rfl⟩
    change m + (x - K.u x • m) ∈ K.K
    rw [K.normed hx,one_smul,add_sub_cancel]
    exact hx
  have hs := Submodule.span_mono (R:=ℝ) him
  rw [← Submodule.map_span,K.spans,Submodule.map_top,LinearMap.range_eq_top.mpr hP] at hs
  exact top_unique hs

variable [FiniteDimensional ℝ V]

theorem section_compact (hc : IsCompact K.K) : IsCompact (K.sectionAt m) := by
  letI := FiniteDimensional.complete ℝ K.Dir
  have hi : Isometry (K.plane m) := (isometry_add_left m).comp isometry_subtype_coe
  exact hi.isClosedEmbedding.isCompact_preimage hc

set_option maxHeartbeats 600000 in
theorem section_interior (hm : m ∈ K.K) : (interior (K.sectionAt m)).Nonempty := by
  have hz : 0 ∈ K.sectionAt m := by change m + (0:V) ∈ K.K; rwa [add_zero]
  apply (section_convex (K:=K) (m:=m)).interior_nonempty_iff_affineSpan_eq_top.mpr
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty
    ⟨0,subset_affineSpan ℝ _ hz⟩).mp
  rw [direction_affineSpan,vectorSpan_eq_span_vsub_set_right ℝ hz]
  simpa using section_spans hm

theorem Full.interior (hm : m ∈ K.K) {z : K.Dir} (hz : K.Full (K.plane m z)) :
    z ∈ interior (K.sectionAt m) := by
  obtain ⟨x,hx⟩ := section_interior hm
  have hx' : K.plane m x ∈ K.K := (interior_subset hx : x ∈ K.sectionAt m)
  obtain ⟨y,hy,t,ht,ht',he⟩ := hz.2 _ hx'
  obtain ⟨w,rfl⟩ := normalized_plane hm (K.normed hy)
  have hw : w ∈ K.sectionAt m := hy
  have heq : t • x + (1-t) • w = z := by
    apply Subtype.ext
    apply add_left_cancel (a:=m)
    exact (plane_combo (m:=m) x w (add_sub_cancel _ _)).trans he
  rw [← heq]
  exact (section_convex (K:=K) (m:=m)).combo_interior_self_mem_interior hx hw ht (sub_nonneg.mpr ht'.le)
    (add_sub_cancel _ _)

theorem Full.section_nhds (hm : K.Full m) : K.sectionAt m ∈ 𝓝 0 := by
  apply mem_interior_iff_mem_nhds.mp
  exact Full.interior hm.1 (by simpa [plane] using hm)

/-- Radial reach in the direction v, in units of v. -/
def reach (K : Body V) (m : V) (v : K.Dir) := (gauge (K.sectionAt m) v)⁻¹

def endpoint (K : Body V) (m : V) (v : K.Dir) := K.plane m (K.reach m v • v)

theorem gauge_strict (hc : IsCompact K.K) (hm : K.Full m) {v : K.Dir} (hv : v ≠ 0) :
    0 < gauge (K.sectionAt m) v :=
  (gauge_pos (absorbent_nhds_zero hm.section_nhds)
    (NormedSpace.isVonNBounded_of_isBounded ℝ (section_compact hc).isBounded)).mpr hv

theorem endpoint_continuous (hc : IsCompact K.K) (hm : K.Full m) :
    ContinuousOn (K.endpoint m) ({0}ᶜ : Set K.Dir) := by
  have hg : Continuous (gauge (K.sectionAt m)) := continuous_gauge section_convex hm.section_nhds
  have hr : ContinuousOn (K.reach m) ({0}ᶜ : Set K.Dir) :=
    hg.continuousOn.inv₀ (fun _ hv => (gauge_strict hc hm hv).ne')
  exact plane_continuous.comp_continuousOn (hr.smul continuousOn_id)

set_option maxHeartbeats 600000 in
theorem endpoint_boundary (hc : IsCompact K.K) (hm : K.Full m) {v : K.Dir} (hv : v ≠ 0) :
    K.endpoint m v ∈ K.K ∧ ¬K.Full (K.endpoint m v) := by
  have hg := gauge_strict hc hm hv
  have hfr : K.reach m v • v ∈ frontier (K.sectionAt m) := by
    apply (gauge_eq_one_iff_mem_frontier (section_convex (K:=K) (m:=m)) hm.section_nhds).mp
    rw [reach,gauge_smul_of_nonneg (inv_pos.mpr hg).le,smul_eq_mul,inv_mul_cancel₀ hg.ne']
  rw [← closure_diff_interior,(section_compact hc).isClosed.closure_eq] at hfr
  exact ⟨hfr.1,fun h => hfr.2 (Full.interior hm.1 h)⟩

end Distinctions.Memory.Body
