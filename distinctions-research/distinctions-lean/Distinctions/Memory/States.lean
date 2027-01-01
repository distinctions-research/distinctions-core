module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# What a Memory Must Do §§6–9

A normalized convex base sits in its unnormalized real span. Full support
is operational: every preparation occurs in some positive decomposition.
All maps below are linear on unnormalized states and hence affine on the base.
-/

noncomputable section
namespace Distinctions.Memory

variable {V J : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup J] [Module ℝ J]

structure Body (V : Type*) [AddCommGroup V] [Module ℝ V] where
  K : Set V
  u : V →ₗ[ℝ] ℝ
  normed : ∀ {x}, x ∈ K → u x = 1
  convex : Convex ℝ K
  spans : Submodule.span ℝ K = ⊤

def mix (p : ℝ) (x y : V) := p • x + (1-p) • y

theorem map_mix (L : V →ₗ[ℝ] J) (p : ℝ) (x y : V) :
    L (mix p x y) = mix p (L x) (L y) := by simp [mix]

@[simp] theorem mix_self (p : ℝ) (x : V) : mix p x x = x := by
  rw [mix,← add_smul,add_sub_cancel,one_smul]

namespace Body
variable {K : Body V} {x y m : V}

def Pure (K : Body V) (x : V) :=
  x ∈ K.K ∧ ∀ {s t : V} {p : ℝ}, s ∈ K.K → t ∈ K.K → 0 < p → p < 1 →
    mix p s t = x → s = x ∧ t = x

def Full (K : Body V) (m : V) :=
  m ∈ K.K ∧ ∀ x ∈ K.K, ∃ y ∈ K.K, ∃ p : ℝ, 0 < p ∧ p < 1 ∧ mix p x y = m

def Positive (K : Body V) (x : V) := ∃ p : ℝ, 0 ≤ p ∧ ∃ y ∈ K.K, x = p • y

theorem mix_mem (hx : x ∈ K.K) (hy : y ∈ K.K) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    mix p x y ∈ K.K := K.convex hx hy hp (sub_nonneg.mpr hp') (by ring)

theorem Pure.branch (h : K.Pure m) (hx : x ∈ K.K) (hy : y ∈ K.K)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (he : mix p x y = m) :
    p • x = p • m := by
  rcases hp.eq_or_lt with h0|h0
  · simp [← h0]
  rcases hp'.eq_or_lt with h1|h1
  · subst p
    simpa [mix] using he
  rw [(h.2 hx hy h0 h1 he).1]

theorem Full.constant {L : Body J} (hm : K.Full m) (A : V →ₗ[ℝ] J)
    (ha : ∀ z ∈ K.K, A z ∈ L.K) (he : L.Pure (A m)) (hx : x ∈ K.K) : A x = A m := by
  obtain ⟨y,hy,p,hp,hq,h⟩ := hm.2 x hx
  exact (he.2 (ha _ hx) (ha _ hy) hp hq ((map_mix A p x y).symm.trans (congrArg A h))).1

/-- A subnormalized branch applied to a full input lands on an extreme ray.
Every output then lies on that ray, including zero-weight branches. -/
theorem Full.rank_one (hm : K.Full m) {P : V →ₗ[ℝ] V}
    (hP : ∀ z ∈ K.K, K.Positive (P z)) {a : V} (ha : K.Pure a)
    {r : ℝ} (hr : 0 < r) (he : P m = r • a) (x : V) :
    P x = K.u (P x) • a := by
  suffices P = (K.u.comp P).smulRight a from LinearMap.congr_fun this x
  apply LinearMap.ext_on K.spans
  intro z hz
  change P z = K.u (P z) • a
  obtain ⟨y,hy,p,hp,hq,hm'⟩ := hm.2 z hz
  obtain ⟨s,hs,w,hw,hw'⟩ := hP z hz
  obtain ⟨t,ht,v,hv,hv'⟩ := hP y hy
  have h := congrArg P hm'
  rw [map_mix,hw',hv',he,mix,smul_smul,smul_smul] at h
  have hn := congrArg K.u h
  simp only [map_add,map_smul,smul_eq_mul,K.normed hw,K.normed hv,K.normed ha.1,mul_one] at hn
  have h1 : 1-p*s/r = (1-p)*t/r := by field_simp; linarith
  have hm'' : mix (p*s/r) w v = a := by
    rw [mix,h1,div_eq_inv_mul,div_eq_inv_mul,← smul_smul r⁻¹,← smul_smul r⁻¹,← smul_add,h,
      inv_smul_smul₀ hr.ne']
  have hl : (p*s)/r ≤ 1 := by
    apply sub_nonneg.mp
    rw [h1]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hq.le) ht) hr.le
  rw [hw',map_smul,K.normed hw,smul_eq_mul,mul_one]
  rcases hs.eq_or_lt with h0|h0
  · simp [← h0]
  have hbr := ha.branch hw hv (by positivity) hl hm''
  rw [smul_right_injective V (show p*s/r ≠ 0 by positivity) hbr]

end Body

/-- The right-hand state conditioned on each binary left test is
subnormalized. Tests on this family distinguish joint states. -/
structure Pair (K : Body V) (H : Body J) where
  prod : V →ₗ[ℝ] V →ₗ[ℝ] J
  left : J →ₗ[ℝ] V
  right : J →ₗ[ℝ] V
  valid : ∀ {x y}, x ∈ K.K → y ∈ K.K → prod x y ∈ H.K
  left_mem : ∀ {z}, z ∈ H.K → left z ∈ K.K
  right_mem : ∀ {z}, z ∈ H.K → right z ∈ K.K
  fst : ∀ {x y}, x ∈ K.K → y ∈ K.K → left (prod x y) = x
  snd : ∀ {x y}, x ∈ K.K → y ∈ K.K → right (prod x y) = y
  Test : Type
  prob : Test → V → ℝ
  cond : Test → J → V
  marginal : ∀ t {z}, z ∈ H.K → prob t (left z) ∈ Set.Icc (0:ℝ) 1
  split : ∀ t {z}, z ∈ H.K → ∃ x ∈ K.K, ∃ y ∈ K.K,
    cond t z = prob t (left z) • x ∧ mix (prob t (left z)) x y = right z
  separate : ∀ t {x y}, x ∈ K.K → y ∈ K.K → cond t (prod x y) = prob t x • y
  tomography : ∀ {z w}, z ∈ H.K → w ∈ H.K → (∀ t, cond t z = cond t w) → z = w

namespace Pair
variable {K : Body V} {H : Body J} (D : Pair K H)

theorem factor {z : J} (hz : z ∈ H.K) (hp : K.Pure (D.right z)) :
    z = D.prod (D.left z) (D.right z) := by
  apply D.tomography hz (D.valid (D.left_mem hz) hp.1)
  intro t
  obtain ⟨x,hx,y,hy,hc,hm⟩ := D.split t hz
  obtain ⟨h₀,h₁⟩ := D.marginal t hz
  rw [hc,D.separate t (D.left_mem hz) hp.1,hp.branch hx hy h₀ h₁ hm]

theorem pure_product {x y : V} (hx : K.Pure x) (hy : K.Pure y) :
    H.Pure (D.prod x y) := by
  refine ⟨D.valid hx.1 hy.1,?_⟩
  intro z w p hz hw h0 h1 he
  have hl := congrArg D.left he
  have hr := congrArg D.right he
  rw [map_mix,D.fst hx.1 hy.1] at hl
  rw [map_mix,D.snd hx.1 hy.1] at hr
  obtain ⟨hzl,hwl⟩ := hx.2 (D.left_mem hz) (D.left_mem hw) h0 h1 hl
  obtain ⟨hzr,hwr⟩ := hy.2 (D.right_mem hz) (D.right_mem hw) h0 h1 hr
  exact ⟨(D.factor hz (hzr.symm ▸ hy)).trans (by rw [hzl,hzr]),
    (D.factor hw (hwr.symm ▸ hy)).trans (by rw [hwl,hwr])⟩

end Pair
end Distinctions.Memory
