module

public import Distinctions.Dimension.Bracket
public import Distinctions.Dimension.MarginalTangent
public import Distinctions.Dimension.NoExtraPlane
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Commuting skew operators cannot span a Euclidean plane in operator norm

Transitive equivariance makes the square of the maximum speed at each axis
equal to a single positive constant times its squared length. We prove the
kernel step using this extremal speed instead of perturbation of rank.
-/
noncomputable section
namespace Distinctions.Memory.Dimension
open scoped RealInnerProductSpace
open Module Metric Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Isometric equivariance acts transitively on the sphere. -/
def Transitive (j : E →ₗ[ℝ] E →ₗ[ℝ] E) :=
  ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
    ∃ U : E ≃ₗᵢ[ℝ] E, U x = y ∧ ∀ a b, U (j a b) = j (U a) (U b)

def Peak (j : E →ₗ[ℝ] E →ₗ[ℝ] E) (c : ℝ) : Prop :=
  (∀ x w, ‖j x w‖ ^ 2 ≤ c * ‖x‖ ^ 2 * ‖w‖ ^ 2) ∧
  ∀ x, x ≠ 0 → ∃ w, ‖w‖ = 1 ∧ ‖j x w‖ ^ 2 = c * ‖x‖ ^ 2

variable {j : E →ₗ[ℝ] E →ₗ[ℝ] E}

private theorem unit {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem peak_exists [FiniteDimensional ℝ E] (hne : j ≠ 0) (ht : Transitive j) :
    ∃ c : ℝ, 0 < c ∧ Peak j c := by
  letI := FiniteDimensional.proper_rclike ℝ E
  obtain ⟨x,b,hb⟩ : ∃ x b, j x b ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext fun x => LinearMap.ext fun b => h x b)
  have hx : x ≠ 0 := by rintro rfl; simp at hb
  let a := ‖x‖⁻¹ • x
  have ha : ‖a‖ = 1 := unit hx
  have hp : j a b ≠ 0 := by
    rw [show a = _ from rfl,map_smul,LinearMap.smul_apply]
    exact smul_ne_zero (by positivity) hb
  obtain ⟨v,hv,hmax⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn
    (show (sphere (0:E) 1).Nonempty from ⟨a,by simpa using ha⟩)
    (j a).continuous_of_finiteDimensional.norm.continuousOn
  have hv' : ‖v‖ = 1 := by simpa using hv
  let m := ‖j a v‖
  have hle (w : E) : ‖j a w‖ ≤ m * ‖w‖ := by
    by_cases hw : w = 0
    · simp [hw]
    have h : ‖j a (‖w‖⁻¹ • w)‖ ≤ m :=
      hmax (show ‖w‖⁻¹ • w ∈ sphere (0:E) 1 from by simpa using unit hw)
    rw [map_smul,norm_smul_of_nonneg (by positivity),← div_eq_inv_mul] at h
    exact (div_le_iff₀ (norm_pos_iff.mpr hw)).mp h
  have hm : 0 < m := pos_of_mul_pos_left ((norm_pos_iff.mpr hp).trans_le (hle b)) (norm_nonneg _)
  refine ⟨m^2,by positivity,?_,?_⟩
  · intro z w
    by_cases hz : z = 0
    · simp [hz]
    obtain ⟨U,hU,he⟩ := ht _ _ (unit hz) ha
    have h := hle (U w)
    rw [← hU,← he,U.norm_map,U.norm_map,map_smul,LinearMap.smul_apply,
      norm_smul_of_nonneg (by positivity),← div_eq_inv_mul] at h
    have ht' := pow_le_pow_left₀ (norm_nonneg _) ((div_le_iff₀ (norm_pos_iff.mpr hz)).mp h) 2
    exact ht'.trans_eq (by ring)
  · intro z hz
    obtain ⟨U,hU,he⟩ := ht _ _ ha (unit hz)
    have h : ‖j z (U v)‖ = ‖z‖ * m := by
      have h' := congrArg norm (he a v)
      rw [U.norm_map,hU,map_smul j _ z,LinearMap.smul_apply,norm_smul_of_nonneg (by positivity)] at h'
      unfold m
      rw [h',mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hz)]
    exact ⟨U v,(U.norm_map _).trans hv',by rw [h]; ring⟩

private theorem touch {c : ℝ} (A : E →ₗ[ℝ] E) (h : ∀ w, ‖A w‖ ^ 2 ≤ c * ‖w‖ ^ 2)
    {x : E} (hx : ‖A x‖ ^ 2 = c * ‖x‖ ^ 2) (y : E) :
    ⟪A x,A y⟫ = c * ⟪x,y⟫ := by
  have hm : IsLocalMax (fun t : ℝ => ‖A x + t • A y‖ ^ 2 - c * ‖x + t • y‖ ^ 2) 0 := by
    filter_upwards with t
    simpa [map_add,hx,sub_nonpos] using sub_nonpos.mpr (by simpa using h (x + t • y) :
      ‖A x + t • A y‖ ^ 2 ≤ c * ‖x + t • y‖ ^ 2)
  have hd (u v : E) : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u
  have ht := hm.hasDerivAt_eq_zero
    ((hd (A x) (A y)).norm_sq.sub ((hd x y).norm_sq.const_mul c))
  simp only [zero_smul,add_zero] at ht
  linarith

variable {c : ℝ}

private theorem peak_square (h : Peak j c) (hk : ∀ x, Skew (j x))
    {z w : E} (hw : ‖j z w‖ ^ 2 = c * ‖z‖ ^ 2 * ‖w‖ ^ 2) :
    j z (j z w) = -(c * ‖z‖ ^ 2) • w := by
  apply ext_inner_right ℝ
  intro y
  rw [hk,real_inner_smul_left,touch (j z) (h.1 z) hw,neg_mul]

/-- At a vector maximizing the speed about z, a commuting axis x has
the same mixed second derivative as the scalar projection onto z. -/
theorem peak_mixed (h : Peak j c) (hk : ∀ x, Skew (j x))
    {z x w : E} (hc : ∀ a, j z (j x a) = j x (j z a))
    (hw : j z (j z w) = -(c * ‖z‖ ^ 2) • w) :
    j z (j x w) = -(c * ⟪z,x⟫) • w := by
  let Z := j z
  let X := j x
  let r := -(c * ‖z‖ ^ 2)
  let a := -(c * ⟪z,x⟫)
  have hw' : Z (Z w) = r • w := hw
  have hx : ∀ b, Z (X b) = X (Z b) := hc
  have hz (b : E) (hb : Z (Z b) = r • b) : ⟪Z (X b),b⟫ = a * ⟪b,b⟫ := by
    have h1 : ‖Z b‖ ^ 2 = c * ‖b‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,← neg_neg ⟪Z b,Z b⟫,← hk z (Z b) b,hb,
        real_inner_smul_left,real_inner_self_eq_norm_sq]
      unfold r
      ring
    have h2 : ∀ u, ‖j.flip b u‖ ^ 2 ≤ c * ‖b‖ ^ 2 * ‖u‖ ^ 2 :=
      fun u => (h.1 u b).trans_eq (by ring)
    have h3 : ⟪Z b,X b⟫ = c * ‖b‖ ^ 2 * ⟪z,x⟫ := touch (j.flip b) h2 h1 x
    rw [hk z,real_inner_comm (Z b),h3,real_inner_self_eq_norm_sq]
    unfold a
    ring
  let q := Z (X w) - a • w
  have hq : Z (Z q) = r • q := by
    unfold q
    rw [map_sub,map_smul,map_sub,map_smul,hx,hx,hw',map_smul,map_smul,smul_sub,smul_comm a,hx]
  have hqw : Z (Z (w+q)) = r • (w+q) := by rw [map_add,map_add,hw',hq,smul_add]
  have ht := hz (w+q) hqw
  have hsym : ⟪Z (X q),w⟫ = ⟪Z (X w),q⟫ := by
    rw [hk z,hk x,neg_neg,← hx,real_inner_comm]
  simp only [map_add,inner_add_left,inner_add_right,hz _ hw',hz _ hq,hsym,
    real_inner_comm w q] at ht
  apply sub_eq_zero.mp
  change q = 0
  refine inner_self_eq_zero.mp (show ⟪q,q⟫ = 0 from ?_)
  change ⟪Z (X w) - a • w,q⟫ = 0
  rw [inner_sub_left,real_inner_smul_left]
  linarith

/-- The spectrum of a fixed operator cannot contain the distinct values
c/(1+n²) forced by two orthogonal commuting unit axes. -/
theorem axis_trivial [FiniteDimensional ℝ E] (hc : 0 < c)
    (h : Peak j c) (hk : ∀ x, Skew (j x)) {x y : E}
    (hx : ‖x‖ = 1) (hy : ⟪x,y⟫ = 0)
    (hxy : ∀ b, j y (j x b) = j x (j y b)) : y = 0 := by
  by_contra hn
  let v := ‖y‖⁻¹ • y
  have hv : ‖v‖ = 1 := unit hn
  have ho : ⟪x,v⟫ = 0 := by simp [v,real_inner_smul_right,hy]
  let X := j x
  let B : End ℝ E := -(X.comp X)
  let p (n : ℕ) := c / (1 + (n:ℝ)^2)
  have hi : Function.Injective p := by
    intro n m he
    unfold p at he
    have hnm : (1+(n:ℝ)^2) = 1+(m:ℝ)^2 := by
      apply mul_left_cancel₀ hc.ne'
      exact ((div_eq_div_iff (by positivity) (by positivity)).mp he).symm
    have heq : (n:ℝ) = m := by nlinarith
    exact_mod_cast heq
  apply Set.infinite_of_injective_forall_mem hi _ (Module.End.finite_spectrum B)
  intro n
  let t := (n:ℝ)
  let z := x + t • v
  let Z := j z
  have hz : ‖z‖ ^ 2 = 1+t^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,ho,norm_smul_of_nonneg (by positivity),hv,hx]
    ring
  have hnx : z ≠ 0 := by intro h0; rw [h0,norm_zero] at hz; nlinarith
  have hzx : ⟪z,x⟫ = 1 := by
    rw [real_inner_comm x z,inner_add_right,real_inner_smul_right,ho,real_inner_self_eq_norm_sq,hx]
    ring
  have hcomm (b : E) : Z (X b) = X (Z b) := by
    simp only [Z,z,v,X,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hxy]
  obtain ⟨w,hw,hw'⟩ := h.2 _ hnx
  have he : Z (Z w) = -(c * ‖z‖ ^ 2) • w :=
    peak_square h hk (by rw [hw',hw];ring)
  have hm : Z (X w) = -(c * ⟪z,x⟫) • w := peak_mixed h hk hcomm he
  rw [hz] at he
  rw [hzx,mul_one] at hm
  apply Module.End.HasEigenvalue.mem_spectrum
  apply Module.End.hasEigenvalue_of_hasEigenvector
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,norm_ne_zero_iff.mp (by rw [hw];norm_num)⟩
  have heq : X (X (Z (Z w))) = (-c) • (-c) • w := by
    rw [← hcomm (Z w),← hcomm w,hm,map_smul,map_smul,← hcomm w,hm]
  rw [he,map_smul,map_smul] at heq
  apply smul_right_injective E (show c*(1+t^2) ≠ 0 from by positivity)
  change (c*(1+t^2)) • -X (X w) = (c*(1+t^2)) • (c/(1+t^2)) • w
  rw [smul_neg,← neg_smul,heq,smul_smul,smul_smul]
  congr 1
  field_simp
  ring

end Distinctions.Memory.Dimension
