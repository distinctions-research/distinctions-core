module

public import Distinctions.Memory.RoundCoordinates
public import Distinctions.Memory.RoundPath

@[expose] public section

/-!
# Countably many boundary energies force one ellipsoid

In dimension at least two the punctured direction space is connected.
The radial endpoint is continuous on it, so any countable set of
endpoint energies is a singleton. Along each ray, subtracting the
endpoint energy from the quadratic form then factors as a strictly
positive term times the excess gauge.
-/

noncomputable section
namespace Distinctions.Memory.InvariantForm
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : Body V} (F : InvariantForm K) {m : V} {r : ℝ}

theorem along (x v : V) (t : ℝ) :
    F.q (x + t • v) = F.q x + 2*t*F.B x v + t^2*F.q v := by
  rw [F.sum,F.scale,map_smul,smul_eq_mul]
  ring

theorem factor_ray (x v : V) (t : ℝ) :
    F.q (x + t • v) - F.q (x+v) =
      (t-1) * (F.q (x+v) - F.q x + t*F.q v) := by
  rw [F.along,F.sum]
  ring

variable [FiniteDimensional ℝ V]

theorem endpoint_constant (hc : IsCompact K.K) (hm : K.Full m)
    (hd : 2 ≤ finrank ℝ K.Dir)
    (h : (F.q '' {x | x ∈ K.K ∧ ¬K.Full x}).Countable) :
    ∃ r, ∀ v : K.Dir, v ≠ 0 → F.q (K.endpoint m v) = r := by
  let f : K.Dir → ℝ := F.q ∘ K.endpoint m
  have hs := punctured_connected hd
  have hf : ContinuousOn f ({0}ᶜ : Set K.Dir) :=
    F.continuous.comp_continuousOn (Body.endpoint_continuous hc hm)
  have hcnt : (f '' ({0}ᶜ : Set K.Dir)).Countable := by
    refine h.mono ?_
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,Body.endpoint_boundary hc hm hz,rfl⟩
  obtain ⟨v,hv⟩ := hs.isConnected.nonempty
  exact ⟨f v,fun _ hz => countable_constant hs.isConnected.isPreconnected hf hcnt hz hv⟩

theorem strict_inside (hc : IsCompact K.K) (hm : K.Full m) {v : K.Dir} (hv : v ≠ 0)
    (hp : F.q (K.endpoint m v) = r) (hn : F.q (K.endpoint m (-v)) = r) : F.q m < r := by
  have hdir {w : K.Dir} (hw : w ≠ 0) (he : F.q (K.endpoint m w) = r)
      (hle : r ≤ F.q m) : F.B m w < 0 := by
    have ht : 0 < K.reach m w := inv_pos.mpr (Body.gauge_strict hc hm hw)
    have hq : 0 < F.q w := F.pos _ (fun hh => hw (Subtype.ext hh))
    change F.q (m + K.reach m w • (w:V)) = r at he
    rw [F.along] at he
    by_contra! hnneg
    linarith only [he,hle,mul_nonneg (mul_pos (by norm_num : (0:ℝ)<2) ht).le hnneg,
      mul_pos (sq_pos_of_pos ht) hq]
  by_contra! hle
  have hp' := hdir hv hp hle
  have hn' := hdir (neg_ne_zero.mpr hv) hn hle
  change F.B m (-(v:V)) < 0 at hn'
  rw [map_neg] at hn'
  linarith

theorem excess (hc : IsCompact K.K) (hm : K.Full m)
    (h : ∀ v : K.Dir, v ≠ 0 → F.q (K.endpoint m v) = r)
    (hr : F.q m < r) (v : K.Dir) :
    ∃ d : ℝ, 0 < d ∧ F.q (K.plane m v) - r = (gauge (K.sectionAt m) v - 1)*d := by
  by_cases hv : v = 0
  · refine ⟨r - F.q m,sub_pos.mpr hr,?_⟩
    simp [hv,Body.plane]
  let t := gauge (K.sectionAt m) v
  have ht : 0 < t := Body.gauge_strict hc hm hv
  let w := t⁻¹ • (v:V)
  have he : F.q (m+w) = r := h v hv
  have hw : t • w = (v:V) := smul_inv_smul₀ ht.ne' _
  refine ⟨r - F.q m + t * F.q w,add_pos_of_pos_of_nonneg (sub_pos.mpr hr)
    (mul_nonneg ht.le (F.nonneg _)),?_⟩
  have hf := F.factor_ray m w t
  rw [he,hw] at hf
  exact hf

theorem of_endpoint_constant (hc : IsCompact K.K) (hm : K.Full m)
    (hr : F.q m < r) (h : ∀ v : K.Dir, v ≠ 0 → F.q (K.endpoint m v) = r) :
    K.K = {x | K.u x = 1 ∧ F.q x ≤ r} := by
  have hdir (v : K.Dir) : K.plane m v ∈ K.K ↔ F.q (K.plane m v) ≤ r := by
    obtain ⟨d,hd,he⟩ := F.excess hc hm h hr v
    have hiff := gauge_le_one_iff_mem_closure (Body.section_convex (K:=K) (m:=m))
      hm.section_nhds (x:=v)
    rw [(Body.section_compact hc).isClosed.closure_eq] at hiff
    change v ∈ K.sectionAt m ↔ _
    rw [← hiff,← sub_nonpos,← sub_nonpos (a:=F.q (K.plane m v)) (b:=r),he]
    constructor
    · exact fun hl => mul_nonpos_of_nonpos_of_nonneg hl hd.le
    intro hm'
    by_contra! hg
    exact not_le_of_gt (mul_pos hg hd) hm'
  ext x
  constructor
  · intro hx
    have hu := K.normed hx
    obtain ⟨v,rfl⟩ := Body.normalized_plane hm.1 hu
    exact ⟨hu,(hdir v).mp hx⟩
  · rintro ⟨hu,hq⟩
    obtain ⟨v,rfl⟩ := Body.normalized_plane hm.1 hu
    exact (hdir v).mpr hq

theorem round (hc : IsCompact K.K) (hm : K.Full m)
    (hd : 2 ≤ finrank ℝ K.Dir)
    (h : (F.q '' {x | x ∈ K.K ∧ ¬K.Full x}).Countable) :
    ∃ r, K.K = {x | K.u x = 1 ∧ F.q x ≤ r} := by
  obtain ⟨r,he⟩ := F.endpoint_constant hc hm hd h
  haveI := Module.nontrivial_of_finrank_pos (R:=ℝ) (M:=K.Dir) (by omega)
  obtain ⟨v,hv⟩ := exists_ne (0:K.Dir)
  have hr := F.strict_inside hc hm hv (he v hv) (he _ (neg_ne_zero.mpr hv))
  exact ⟨r,F.of_endpoint_constant hc hm hr he⟩

end Distinctions.Memory.InvariantForm
