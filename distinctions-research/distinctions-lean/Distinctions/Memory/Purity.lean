module

public import Distinctions.Memory.Registration
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Distinctions.Memory.Metric

@[expose] public section

/-! # Purity and rank-one conditional channels (What a Memory Must Do §9)

Maximize the strictly convex quadratic form supplied by the polar.
The ambient norm need not come from an inner product.
-/
noncomputable section
namespace Distinctions.Memory

variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [AddCommGroup J] [Module ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H}

omit [FiniteDimensional ℝ V] in
private theorem max_mix (F : InvariantForm K) {x y z : V} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (he : mix p x y = z) (hx : F.q x ≤ F.q z) (hy : F.q y ≤ F.q z) : x = z ∧ y = z := by
  have h : p * F.q x + (1-p) * F.q y - F.q z = p * (1-p) * F.q (x-y) := by
    rw [← he]
    simp only [mix,InvariantForm.q,map_add,map_sub,map_smul,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    ring
  have heq : x = y := by
    by_contra hn
    have hpos := mul_pos (mul_pos hp (sub_pos.mpr hp')) (F.pos _ (sub_ne_zero.mpr hn))
    change 0 < p * (1-p) * F.q (x-y) at hpos
    rw [← h] at hpos
    linarith only [hpos,mul_le_mul_of_nonneg_left hx hp.le,
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp'.le)]
  rw [heq,mix_self] at he
  exact ⟨heq.trans he,he⟩

namespace Reader
variable (R : Reader D) {x y : V}

/-- Maximizing a strictly convex auxiliary function avoids any
assumption of a preferred decomposition into pure states. -/
theorem pure_witness (hc : IsCompact K.K) (hx : x ∈ K.K) (h₁ : R.pointer x = R.r) :
    ∃ z, K.Pure z ∧ R.pointer z = R.r := by
  let F := K.K ∩ {v | R.pointer v = R.r}
  have hf : IsCompact F := hc.inter_right
    (isClosed_eq R.pointer.continuous_of_finiteDimensional continuous_const)
  obtain ⟨z,⟨hz,he⟩,hm⟩ := hf.exists_isMaxOn ⟨x,hx,h₁⟩ (K.invariantForm hc).continuous.continuousOn
  refine ⟨z,⟨hz,?_⟩,he⟩
  intro a b p ha hb hp hq hh
  have ht : mix p (R.pointer a) (R.pointer b) = R.r :=
    (map_mix R.pointer p a b).symm.trans ((congrArg R.pointer hh).trans he)
  obtain ⟨ha',hb'⟩ := R.yes.2 (R.pointer_mem ha) (R.pointer_mem hb) hp hq ht
  exact max_mix (K.invariantForm hc) hp hq hh (hm (show a ∈ F from ⟨ha,ha'⟩)) (hm (show b ∈ F from ⟨hb,hb'⟩))

omit [FiniteDimensional ℝ V] in
theorem residual_pure (hx : K.Pure x) (he : R.pointer x = R.r) :
    K.Pure (R.branch x) := by
  have ha : H.Pure (R.run x) := R.gate.pure (D.pure_product hx R.ready)
  rw [R.yes_branch hx.1 he]
  refine ⟨D.left_mem ha.1,?_⟩
  intro a b p ha' hb' hp hq hm
  have ht : mix p (D.prod a R.r) (D.prod b R.r) = R.run x :=
    (map_mix (D.prod.flip R.r) p a b).symm.trans
      ((congrArg (D.prod.flip R.r) hm).trans (R.yes_product hx.1 he).symm)
  obtain ⟨h₁,h₂⟩ := ha.2 (D.valid ha' R.yes.1) (D.valid hb' R.yes.1) hp hq ht
  exact ⟨(D.fst ha' R.yes.1).symm.trans (congrArg D.left h₁),
    (D.fst hb' R.yes.1).symm.trans (congrArg D.left h₂)⟩

end Reader

namespace Access
variable (A : Access D) {x y : V} {R : Reader D}

/-- Each selected answer has just one possible residual preparation. -/
theorem reader_pure (hc : IsCompact K.K) (hR : A.available R)
    (hx : x ∈ K.K) (hy : y ∈ K.K) (h₁ : R.pointer x = R.r) (h₀ : R.pointer y = R.s) :
    K.Pure x ∧ K.Pure (R.branch x) ∧
    (∀ v, R.branch v = R.effect v • R.branch x) ∧
    (∀ v ∈ K.K, R.pointer v = R.r → v = x) := by
  obtain ⟨z,hz,he⟩ := R.pure_witness hc hx h₁
  have hm := A.full_answers hR hz.1 hy he h₀
  have ha := R.residual_pure hz he
  have hs : R.branch (mix (1/2) z y) = (1/2:ℝ) • R.branch z := by
    rw [map_mix,R.no_branch hy h₀,mix,smul_zero,add_zero]
  have hr (v : V) := hm.rank_one (P := R.branch) (fun _ h => R.positive _ (R.run_mem h))
    ha (by norm_num) hs v
  have hu (v : V) (hv : v ∈ K.K) (hh : R.pointer v = R.r) : v = z := by
    have hb : R.branch v = R.branch z := by
      have hv' : K.u (R.branch v) = 1 := by
        rw [R.yes_branch hv hh,K.normed (D.left_mem (R.run_mem hv))]
      rw [hr v,hv',one_smul]
    calc
      v = R.restore v := (R.restored hv hh).symm
      _ = R.restore z := by simp only [Reader.restore,LinearMap.comp_apply,hb]
      _ = z := R.restored hz.1 he
  have hxz := hu x hx h₁
  subst x
  refine ⟨hz,ha,?_,hu⟩
  have hmass : K.u ∘ₗ R.branch = R.effect := by
    apply LinearMap.ext_on K.spans
    intro v hv
    exact R.mass _ (R.run_mem hv)
  intro v
  rw [hr v,show K.u (R.branch v) = R.effect v from LinearMap.congr_fun hmass v]

include A in
theorem boundary_pure (hc : IsCompact K.K) (hx : x ∈ K.K) (hn : ¬K.Full x) : K.Pure x := by
  obtain ⟨r,hr,hh,z,hz,hz'⟩ := A.cover _ hx hn
  exact (A.reader_pure hc hr hx hz hh hz').1

include A in
theorem strict_convex (hc : IsCompact K.K) (hx : x ∈ K.K) (hy : y ∈ K.K)
    (hne : x ≠ y) {p : ℝ} (hp : 0 < p) (hq : p < 1) : K.Full (mix p x y) := by
  by_contra hn
  have h := A.boundary_pure hc (Body.mix_mem hx hy hp.le hq.le) hn
  obtain ⟨h₁,h₂⟩ := h.2 hx hy hp hq rfl
  exact hne (h₁.trans h₂.symm)

include A in
theorem singleton_face (hc : IsCompact K.K) {e : V →ₗ[ℝ] ℝ}
    (he : ∀ z ∈ K.K, e z ≤ 1) {w} (hw : w ∈ K.K) (h₀ : e w = 0)
    (hx : x ∈ K.K) (hy : y ∈ K.K) (h₁ : e x = 1) (h₂ : e y = 1) : x = y := by
  by_contra hn
  have h := A.strict_convex hc hx hy hn (p := 1/2) (by norm_num) (by norm_num)
  obtain ⟨z,hz,p,hp,hq,hm⟩ := h.2 w hw
  have ht := congrArg e hm
  simp only [mix,map_add,map_smul,smul_eq_mul,h₀,h₁,h₂] at ht
  linarith only [ht,hp,mul_le_mul_of_nonneg_left (he z hz) (sub_nonneg.mpr hq.le)]

theorem filter_eq (hc : IsCompact K.K) (hR : A.available R)
    (hx : x ∈ K.K) (hy : y ∈ K.K) (h₁ : R.pointer x = R.r) (h₀ : R.pointer y = R.s)
    (v : V) : R.restore v = R.effect v • x := by
  have he := (A.reader_pure hc hR hx hy h₁ h₀).2.2.1 v
  conv_rhs => rw [← R.restored hx h₁]
  simp only [Reader.restore,LinearMap.comp_apply]
  rw [he,map_smul,map_smul,map_smul]

end Access
end Distinctions.Memory

