module

public import Distinctions.Memory.RoundInterval
public import Distinctions.Memory.Gauge
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# The center, radius, and whole sphere of answers

The fixed center is the normalized vector dual to the mass functional.
No group averaging of preparations is required. Its orthogonal complement
is the zero-mass space, which therefore has a genuine centered ball.
-/

noncomputable section
namespace Distinctions.Memory.InvariantForm
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {K : Body V} (F : InvariantForm K) {m : V}

/-- A zero-dimensional body is a point. In one dimension reflection
interchanges the ends. Countability is used only from dimension two on. -/
theorem round_any (hc : IsCompact K.K) (hm : K.Full m)
    (h : (F.q '' {x | x ∈ K.K ∧ ¬K.Full x}).Countable) :
    ∃ r, K.K = {x | K.u x = 1 ∧ F.q x ≤ r} := by
  by_cases h₀ : finrank ℝ K.Dir = 0
  · haveI : Subsingleton K.Dir := Module.finrank_zero_iff.mp h₀
    have he {x} (hx : K.u x = 1) : x = m := by
      obtain ⟨v,rfl⟩ := Body.normalized_plane hm.1 hx
      rw [Subsingleton.elim v 0]
      simp [Body.plane]
    refine ⟨F.q m,?_⟩
    ext x
    constructor
    · intro hx
      exact ⟨K.normed hx,le_of_eq (congrArg F.q (he (K.normed hx)))⟩
    · rintro ⟨hx,_⟩
      rw [he hx]
      exact hm.1
  by_cases h₁ : finrank ℝ K.Dir = 1
  · exact F.interval hc hm h₁
  exact F.round hc hm (by omega) h

theorem center (hm : m ∈ K.K) :
    ∃ c, K.u c = 1 ∧ (∀ C : Gate K, C.U c = c) ∧
      ∀ v : K.Dir, F.q (K.plane c v) = F.q c + F.q v := by
  have hi : Function.Injective F.B := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra h
    have hp := F.pos x h
    rw [hx,LinearMap.zero_apply] at hp
    exact lt_irrefl _ hp
  have he : finrank ℝ V = finrank ℝ (V →ₗ[ℝ] ℝ) := Subspace.dual_finrank_eq.symm
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi K.u
  have hz' : z ≠ 0 := by
    intro h
    have hu := K.normed hm
    rw [← hz,h,map_zero,LinearMap.zero_apply] at hu
    exact zero_ne_one hu
  have hp : 0 < K.u z := by rw [← hz]; exact F.pos z hz'
  let c := (K.u z)⁻¹ • z
  have hu : K.u c = 1 := by rw [show c = _ from rfl, map_smul,smul_eq_mul,inv_mul_cancel₀ hp.ne']
  refine ⟨c,hu,?_,?_⟩
  · intro C
    have hf : C.U z = z := by
      apply hi
      apply LinearMap.ext
      intro w
      obtain ⟨a,rfl⟩ := C.U.surjective w
      rw [F.invariant C,hz]
      exact (Body.preserves C.U.toLinearMap (fun _ h => C.fwd h) a).symm
    exact (map_smul C.U _ _).trans (congrArg ((K.u z)⁻¹ • ·) hf)
  · intro v
    rw [Body.plane,F.sum]
    have hv : F.B c v = 0 := by
      unfold c
      rw [map_smul,hz,LinearMap.smul_apply,LinearMap.mem_ker.mp v.property,smul_zero]
    rw [hv,mul_zero,add_zero]

omit [FiniteDimensional ℝ V] in
theorem mix_energy (x y : V) (p : ℝ) :
    F.q (mix p x y) = p * F.q x + (1-p) * F.q y - p*(1-p)*F.q (x-y) := by
  simp only [mix,sub_eq_add_neg,F.sum,F.scale,q,map_add,map_neg,map_smul,LinearMap.add_apply,
    LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul,F.symm y x]
  ring

omit [FiniteDimensional ℝ V] in
theorem Full_energy_lt {r : ℝ} (hm : K.Full m) (h : ∀ x ∈ K.K, F.q x ≤ r)
    {a : V} (ha : a ∈ K.K) (hne : a ≠ m) : F.q m < r := by
  obtain ⟨y,hy,p,hp,hq,hp'⟩ := hm.2 a ha
  have hay : a ≠ y := by
    intro he
    rw [← he,mix_self] at hp'
    exact hne hp'
  have hv : 0 < F.q (a-y) := F.pos _ (sub_ne_zero.mpr hay)
  rw [← hp',F.mix_energy]
  have ht := sub_pos.mpr hq
  linarith only [mul_pos (mul_pos hp ht) hv,mul_le_mul_of_nonneg_left (h a ha) hp.le,
    mul_le_mul_of_nonneg_left (h y hy) ht.le]

/-- Exact ball and sphere in the direction space, with R the squared
radius. The center is full and is fixed by every body automorphism. -/
theorem centered (hc : IsCompact K.K) (hm : K.Full m) (hd : 0 < finrank ℝ K.Dir)
    (h : (F.q '' {x | x ∈ K.K ∧ ¬K.Full x}).Countable) :
    ∃ c R, K.Full c ∧ (∀ C : Gate K, C.U c = c) ∧ 0 < R ∧
      (∀ v : K.Dir, K.plane c v ∈ K.K ↔ F.q v ≤ R) ∧
      ∀ v : K.Dir, (K.plane c v ∈ K.K ∧ ¬K.Full (K.plane c v)) ↔ F.q v = R := by
  obtain ⟨r,hr⟩ := F.round_any hc hm h
  obtain ⟨c,hu,hfix,he⟩ := F.center hm.1
  have hle (x : V) (hx : x ∈ K.K) : F.q x ≤ r := ((Set.ext_iff.mp hr x).mp hx).2
  haveI := Module.nontrivial_of_finrank_pos hd
  obtain ⟨v,hv⟩ := exists_ne (0:K.Dir)
  obtain ⟨ha,hna⟩ := Body.endpoint_boundary hc hm hv
  have hne : K.endpoint m v ≠ m := fun h => hna (h.symm ▸ hm)
  have hi := F.Full_energy_lt hm hle ha hne
  have hcq : F.q c < r := by
    let w : K.Dir := ⟨m-c, LinearMap.mem_ker.mpr (by rw [map_sub,K.normed hm.1,hu,sub_self])⟩
    have hw : K.plane c w = m := by change c + (m-c) = _; abel
    have ht := he w
    rw [hw] at ht
    linarith only [ht,hi,F.nonneg w]
  have hc' : c ∈ K.K := (Set.ext_iff.mp hr c).mpr ⟨hu,hcq.le⟩
  have hb (w : K.Dir) : K.plane c w ∈ K.K ↔ F.q w ≤ r-F.q c := by
    rw [Set.ext_iff.mp hr]
    simp only [mem_setOf_eq,Body.plane_norm hc',true_and,he]
    constructor <;> intro hw <;> linarith
  have hf (w : K.Dir) (hw : F.q w < r-F.q c) : K.Full (K.plane c w) := by
    apply Body.interior_full hc'
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (IsOpen.mem_nhds (isOpen_lt (F.continuous.comp continuous_subtype_val) continuous_const) hw)
      (fun z hz => (hb z).mpr (le_of_lt hz)))
  have hfc : K.Full c := by
    have hz := hf 0 (by change F.q 0 < _; rw [F.zero]; exact sub_pos.mpr hcq)
    simpa [Body.plane] using hz
  refine ⟨c,_,hfc,hfix,sub_pos.mpr hcq,hb,fun w => ?_⟩
  constructor
  · rintro ⟨hw,hn⟩
    exact ((hb w).mp hw).eq_or_lt.resolve_right (fun hlt => hn (hf w hlt))
  · intro hw
    refine ⟨(hb w).mpr hw.le,?_⟩
    intro hfull
    have hne' : c ≠ K.plane c w := fun heq => by
      have hq := he w
      rw [← heq] at hq
      linarith only [hq,hw,hcq]
    have hlt := F.Full_energy_lt hfull hle hc' hne'
    linarith only [hlt,he w,hw]

end Distinctions.Memory.InvariantForm
