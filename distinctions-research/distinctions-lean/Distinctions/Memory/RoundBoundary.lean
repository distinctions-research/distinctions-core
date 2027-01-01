module

public import Distinctions.Memory.Round

@[expose] public section

/-!
# The entire operational boundary is path connected

Full support and interior relative to the normalization plane coincide.
For dimension at least two every pair of boundary states can be joined
through radial endpoints, even before choosing an invariant form.
-/

noncomputable section
namespace Distinctions.Memory.Body
open Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : Body V} {m : V}

theorem interior_full (hm : m ∈ K.K) {z : K.Dir} (hz : z ∈ interior (K.sectionAt m)) :
    K.Full (K.plane m z) := by
  refine ⟨(interior_subset hz : z ∈ K.sectionAt m),?_⟩
  intro x hx
  obtain ⟨w,rfl⟩ := normalized_plane hm (K.normed hx)
  have hnear : Tendsto (fun t : ℝ => z + t • (z-w)) (𝓝[>] 0) (𝓝 z) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun t : ℝ => z + t • (z-w)) from
      continuous_const.add (continuous_id.smul continuous_const)).continuousWithinAt
      (s:=Set.Ioi 0) (x:=0)
  obtain ⟨t,ht,hw⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0).and
    (hnear.eventually (mem_interior_iff_mem_nhds.mp hz))).exists
  change 0 < t at ht
  have ht' : 0 < 1+t := by linarith
  let p := t/(1+t)
  have hp : p < 1 := (div_lt_one ht').mpr (by linarith)
  refine ⟨_,show K.plane m (z + t • (z-w)) ∈ K.K from hw,p,div_pos ht ht',hp,?_⟩
  have hs : (1-p)*t = p := by unfold p; field_simp
  rw [mix,← plane_combo _ _ (add_sub_cancel _ _),smul_add,smul_smul,hs,sub_smul,
    one_smul,smul_sub]
  congr 1
  abel

variable [FiniteDimensional ℝ V]

theorem relative_interior_iff (hm : m ∈ K.K) {z : K.Dir} :
    z ∈ interior (K.sectionAt m) ↔ K.Full (K.plane m z) :=
  ⟨interior_full hm,Full.interior hm⟩

theorem radial_boundary (hc : IsCompact K.K) (hm : K.Full m) :
    (K.endpoint m '' ({0}ᶜ : Set K.Dir)) = {x | x ∈ K.K ∧ ¬K.Full x} := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact endpoint_boundary hc hm hv
  · rintro ⟨hx,hn⟩
    obtain ⟨v,rfl⟩ := normalized_plane hm.1 (K.normed hx)
    have hv : v ≠ 0 := by
      rintro rfl
      exact hn (by simpa [plane] using hm)
    have hfr : v ∈ frontier (K.sectionAt m) := by
      rw [← closure_diff_interior,(section_compact hc).isClosed.closure_eq]
      exact ⟨hx,fun hi => hn (interior_full hm.1 hi)⟩
    have hg := (gauge_eq_one_iff_mem_frontier (section_convex (K:=K) (m:=m))
      hm.section_nhds).mpr hfr
    exact ⟨v,hv,by simp [endpoint,reach,hg]⟩

theorem boundary_connected (hc : IsCompact K.K) (hm : K.Full m)
    (hd : 2 ≤ Module.finrank ℝ K.Dir) :
    IsPathConnected {x | x ∈ K.K ∧ ¬K.Full x} := by
  rw [← radial_boundary hc hm]
  exact (punctured_connected hd).image' (endpoint_continuous hc hm)

end Distinctions.Memory.Body
