module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# One return, Test D (sections 33–36)

The inputs on the work space are the two coefficient equations of section 35.
The geometric inputs are the current bound along regular branches and one
sequence approaching the long-wave current ratio. We prove the sharp supremum
of squared directional phase derivatives. The path-window argument giving the
coefficients and the real-space kernel estimate of section 37 are separate.
-/

namespace Distinctions.OneReturn

open scoped InnerProductSpace
open Filter Topology

/-- Coefficients of the quadratic and linear powers of z in the column test. -/
structure Coefficients {R : Type*} [Ring R] [StarRing R] (u v f L : R) : Prop where
  quadratic : star u * u = star v * v
  linear : u + star u + star f * f + star v * v + star L * L = 0

/-- The two coefficient conditions give a single identity of operators. -/
theorem Coefficients.budget {R : Type*} [Ring R] [StarRing R]
    {u v f L : R} (a : Coefficients u v f L) :
    star (1 + u) * (1 + u) + star f * f + star L * L = 1 := by
  rw [star_add, star_one, add_mul, one_mul, mul_add, mul_one, a.quadratic]
  have e := congrArg (fun t : R => 1 + t) a.linear
  rw [add_zero] at e
  exact Eq.trans (by abel) e

section Work

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A complex work space can be viewed with its underlying real inner product. -/
noncomputable def rate (u : E →L[ℝ] E) : E →L[ℝ] E := (-1 / 2 : ℝ) • (u + star u)

/-- Probability at a unit input, with the localized spatial weight included. -/
noncomputable def click (L : E →L[ℝ] E) (w : E) : ℝ := 4 / 9 * ‖L w‖ ^ 2

variable {u v f L : E →L[ℝ] E} {w : E} {q ε : ℝ}

theorem Coefficients.normBudget (a : Coefficients u v f L) (w : E) :
    ‖w + u w‖ ^ 2 + ‖f w‖ ^ 2 + ‖L w‖ ^ 2 = ‖w‖ ^ 2 := by
  have h := congrArg (fun T : E →L[ℝ] E => ⟪T w, w⟫_ℝ) a.budget
  change ⟪star (1 + u) ((1 + u : E →L[ℝ] E) w) + star f (f w) + star L (L w), w⟫_ℝ =
    ⟪w, w⟫_ℝ at h
  simp only [inner_add_left, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq] at h
  exact h

/-- At a unit eigenvector the loss splits into the squared rate error,
the component of u w perpendicular to w, and the competing f channel. -/
theorem Coefficients.loss (a : Coefficients u v f L) (unit : ‖w‖ = 1)
    (eigen : rate u w = q • w) :
    (1 - q) ^ 2 + ‖u w + q • w‖ ^ 2 + ‖f w‖ ^ 2 + ‖L w‖ ^ 2 = 1 := by
  have h := congrArg (fun x : E => ⟪x, w⟫_ℝ) eigen
  change ⟪(-1 / 2 : ℝ) • (u w + star u w), w⟫_ℝ = ⟪q • w, w⟫_ℝ at h
  simp only [real_inner_smul_left, inner_add_left, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, unit] at h
  rw [real_inner_comm (u w) w] at h
  have he : ⟪u w, w⟫_ℝ = -q := by linarith only [h]
  have b := a.normBudget w
  rw [norm_add_sq_real, real_inner_comm (u w) w, he, unit] at b
  rw [norm_add_sq_real, real_inner_smul_right, he, norm_smul, Real.norm_eq_abs, unit,
    mul_one, sq_abs]
  linarith only [b]

theorem Coefficients.clickBound (a : Coefficients u v f L) (unit : ‖w‖ = 1) :
    click L w ≤ 4 / 9 := by
  have h := a.normBudget w
  rw [unit] at h
  unfold click
  linarith only [h, sq_nonneg ‖w + u w‖, sq_nonneg ‖f w‖]

theorem Coefficients.rateBounds (a : Coefficients u v f L) (unit : ‖w‖ = 1)
    (eigen : rate u w = q • w) (hε : 0 ≤ ε)
    (service : 4 / 9 * (1 - ε) ≤ click L w) :
    1 - √ε ≤ q ∧ q ≤ 1 + √ε := by
  unfold click at service
  have h : |1 - q| ≤ √ε := by
    rw [Real.le_sqrt (abs_nonneg _) hε, sq_abs]
    linarith only [a.loss unit eigen, service, sq_nonneg ‖u w + q • w‖, sq_nonneg ‖f w‖]
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> linarith only [hl, hu]

end Work

/-- A regular branch at one point on a directional line. Only local agreement
of the dispersion relation is needed. No choice of inverse cosine is fixed. -/
structure Branch (q : ℝ) where
  x : ℝ → ℝ
  ω : ℝ → ℝ
  t : ℝ
  dx : ℝ
  dω : ℝ
  band : HasDerivAt x dx t
  phase : HasDerivAt ω dω t
  relation : (fun s => Real.cos (ω s)) =ᶠ[𝓝 t] (fun s => 1 - q * (1 - x s ^ 2))
  inside : x t ^ 2 < 1
  current : 3 * dx ^ 2 ≤ 2 * (1 - x t ^ 2)

namespace Branch

variable {q : ℝ} (b : Branch q)

/-- Differentiate both sides before squaring. -/
theorem chain :
    (1 - (1 - q * (1 - b.x b.t ^ 2)) ^ 2) * b.dω ^ 2 =
      4 * q ^ 2 * b.x b.t ^ 2 * b.dx ^ 2 := by
  have dx : HasDerivAt (fun s => b.x s ^ 2) (b.dx * b.x b.t + b.x b.t * b.dx) b.t := by
    simp only [sq]
    exact b.band.mul b.band
  have dr := ((dx.const_sub 1).const_mul q).const_sub 1
  have d := (b.phase.cos.congr_of_eventuallyEq b.relation.symm).unique dr
  have tr := Real.sin_sq_add_cos_sq (b.ω b.t)
  have rel : Real.cos (b.ω b.t) = 1 - q * (1 - b.x b.t ^ 2) := b.relation.eq_of_nhds
  rw [rel] at tr
  rw [show 1 - (1 - q * (1 - b.x b.t ^ 2)) ^ 2 = Real.sin (b.ω b.t) ^ 2 by
    linarith only [tr], ← neg_sq (Real.sin _), ← mul_pow, d]
  ring

/-- Current divided by the vanishing band gap, in squared-slope units. -/
noncomputable def ratio : ℝ := b.dx ^ 2 / (1 - b.x b.t ^ 2)

theorem denominator (lo : 0 < q) (hi : q < 2) :
    0 < 2 - q * (1 - b.x b.t ^ 2) := by
  linarith only [hi, mul_nonneg lo.le (sq_nonneg (b.x b.t))]

theorem slopeFormula (lo : 0 < q) (hi : q < 2) :
    b.dω ^ 2 = 4 * q * b.x b.t ^ 2 * b.ratio / (2 - q * (1 - b.x b.t ^ 2)) := by
  rw [eq_div_iff (b.denominator lo hi).ne', ratio, ← mul_div_assoc,
    eq_div_iff (sub_pos.mpr b.inside).ne']
  apply mul_left_cancel₀ lo.ne'
  linarith only [b.chain]

/-- No regular interior branch realizes the limiting speed. -/
theorem strict (lo : 0 < q) (hi : q < 2) : b.dω ^ 2 < 4 * q / 3 := by
  have h : b.ratio ≤ 2 / 3 := by
    rw [ratio, div_le_iff₀ (sub_pos.mpr b.inside)]
    linarith only [b.current]
  rw [b.slopeFormula lo hi, div_lt_iff₀ (b.denominator lo hi)]
  have slack := mul_pos lo (mul_pos (sub_pos.mpr hi) (sub_pos.mpr b.inside))
  linarith only [slack, mul_le_mul_of_nonneg_left h
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) lo.le) (sq_nonneg (b.x b.t)))]

/-- The vanishing numerator and denominator have been cancelled before
taking limits. The hypotheses involve only the junction band, never ω'. -/
theorem longWave {α : Type*} {l : Filter α} (B : α → Branch q)
    (lo : 0 < q) (hi : q < 2)
    (edge : Tendsto (fun i => (B i).x (B i).t ^ 2) l (𝓝 1))
    (acoustic : Tendsto (fun i => (B i).ratio) l (𝓝 (2 / 3))) :
    Tendsto (fun i => (B i).dω ^ 2) l (𝓝 (4 * q / 3)) := by
  have hnum := (edge.const_mul (4 * q)).mul acoustic
  have hden := ((edge.const_sub 1).const_mul q).const_sub 2
  have h := hnum.div hden (by norm_num)
  rw [show 4 * q * 1 * (2 / 3) / (2 - q * (1 - 1)) = 4 * q / 3 by ring] at h
  exact h.congr' (Eventually.of_forall fun i => ((B i).slopeFormula lo hi).symm)

/-- The family may include all directions and all regular momenta.
A single approach to the edge suffices to establish sharpness. -/
theorem sharp {ι : Type*} (B : ι → Branch q) (lo : 0 < q) (hi : q < 2)
    {α : Type*} {l : Filter α} [l.NeBot] (path : α → ι)
    (edge : Tendsto (fun i => (B (path i)).x (B (path i)).t ^ 2) l (𝓝 1))
    (acoustic : Tendsto (fun i => (B (path i)).ratio) l (𝓝 (2 / 3))) :
    IsLUB (Set.range fun i => (B i).dω ^ 2) (4 * q / 3) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact ((B i).strict lo hi).le
  · intro m hm
    exact le_of_tendsto (longWave (fun i => B (path i)) lo hi edge acoustic)
      (Eventually.of_forall fun i => hm ⟨path i, rfl⟩)

end Branch

/-- The sharp service-to-speed interval for a work sector. The input p is
the infimum of the localized click probabilities. It need not be attained.
The output c² is the least upper bound over regular squared phase slopes. -/
theorem testD {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u v f L : E →L[ℝ] E} {p q ε : ℝ} {w : E}
    (a : Coefficients u v f L) (unit : ‖w‖ = 1) (eigen : rate u w = q • w)
    (floor : IsGLB {r | ∃ x : E, ‖x‖ = 1 ∧ r = click L x} p)
    (hε : 0 ≤ ε) (small : ε < 1) (service : 4 / 9 * (1 - ε) ≤ p)
    {ι : Type*} (B : ι → Branch q)
    {α : Type*} {l : Filter α} [l.NeBot] (path : α → ι)
    (edge : Tendsto (fun i => (B (path i)).x (B (path i)).t ^ 2) l (𝓝 1))
    (acoustic : Tendsto (fun i => (B (path i)).ratio) l (𝓝 (2 / 3))) :
    p ≤ 4 / 9 ∧ ∃ cSq : ℝ, IsLUB (Set.range fun i => (B i).dω ^ 2) cSq ∧
      1 - √ε ≤ 3 * cSq / 4 ∧ 3 * cSq / 4 ≤ 1 + √ε := by
  have hw : p ≤ click L w := floor.1 ⟨w, unit, rfl⟩
  have hs : √ε < 1 := (Real.sqrt_lt hε zero_le_one).mpr (by simpa using small)
  obtain ⟨hl, hu⟩ := a.rateBounds unit eigen hε (service.trans hw)
  refine ⟨hw.trans (a.clickBound unit), 4 * q / 3,
    Branch.sharp B (by linarith only [hl, hs]) (by linarith only [hu, hs])
      path edge acoustic, ?_, ?_⟩ <;> linarith only [hl, hu]

section Endpoints

variable {R : Type*} [Ring R] [StarRing R]

/-- The two-mode step with equal diagonal blocks. -/
def step (B C : R) : Matrix (Fin 2) (Fin 2) R := !![B, -C; C, B]

theorem step_unitary {B C : R} (s : star C = C)
    (left : star B * B + C * C = 1) (right : B * star B + C * C = 1)
    (cross : star B * C = C * B) (other : B * C = C * star B) :
    step B C ∈ unitary (Matrix (Fin 2) (Fin 2) R) := by
  rw [Unitary.mem_iff]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, step,
      s, left, right, cross, other, add_comm (C * C)]

variable [Algebra ℝ R] [StarModule ℝ R]

omit [StarRing R] [StarModule ℝ R] in
private theorem balance {A B h : R} {q ℓ : ℝ}
    (sum : A + B = -(h * h + h * h)) (prod : A * B = h * h)
    (weight : ℓ ^ 2 = q * (2 - q)) :
    (1 + q • A) * (1 + q • B) + (ℓ • h) * (ℓ • h) = 1 := by
  calc
    _ = 1 + q • (A + B) + (q ^ 2 : ℝ) • (A * B) + (ℓ ^ 2 : ℝ) • (h * h) := by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    _ = _ := by rw [weight, sum, prod]; module

/-- Spatial relations used by the endpoint constructions. They hold for
h = P - Q and k = P + Q - 1 from any two orthogonal projections. -/
structure Spatial (h k : R) : Prop where
  hself : star h = h
  kself : star k = k
  squares : h * h + k * k = 1
  anti : k * h = -(h * k)

variable {h k : R} {q ℓ ε : ℝ}

/-- The construction works in a noncommutative real star algebra. In
particular h and k need not be scalar or simultaneously diagonalizable. -/
theorem Spatial.walk (a : Spatial h k) (weight : ℓ ^ 2 = q * (2 - q)) :
    step (1 + q • (h * (k - h))) (ℓ • h) ∈ unitary (Matrix (Fin 2) (Fin 2) R) := by
  let S := k - h
  have s : star S = S := by unfold S; rw [star_sub, a.hself, a.kself]
  have ss : S * S = 1 := by
    unfold S
    rw [sub_mul, mul_sub, mul_sub, a.anti, ← a.squares]
    abel
  have sum : S * h + h * S = -(h * h + h * h) := by
    unfold S
    rw [sub_mul, mul_sub, a.anti]
    abel
  have comm : S * (h * h) = h * h * S := by
    unfold S
    rw [sub_mul, mul_sub, ← mul_assoc k, a.anti, neg_mul, mul_assoc h k,
      a.anti, mul_neg, neg_neg, mul_assoc h h h, mul_assoc h h k]
  have left : S * h * (h * S) = h * h := by
    rw [← mul_assoc, mul_assoc S, comm, mul_assoc, ss, mul_one]
  have right : h * S * (S * h) = h * h := by
    rw [← mul_assoc, mul_assoc h, ss, mul_one]
  have adj : star (1 + q • (h * S)) = 1 + q • (S * h) := by
    rw [star_add, star_one, star_smul, star_trivial, star_mul, a.hself, s]
  apply step_unitary
  · rw [star_smul, star_trivial, a.hself]
  · rw [adj]
    exact balance sum left weight
  · rw [adj]
    exact balance (by rw [add_comm, sum]) right weight
  · rw [adj, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, mul_assoc S, comm, mul_assoc h h, smul_comm ℓ]
  · rw [adj, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, mul_assoc h S, smul_comm ℓ]

omit [Algebra ℝ R] [StarModule ℝ R] in
/-- Orthogonal projections need not commute with one another. -/
theorem Spatial.ofProjections {P Q : R} (ps : star P = P) (qs : star Q = Q)
    (pp : P * P = P) (qq : Q * Q = Q) : Spatial (P - Q) (P + Q - 1) := by
  constructor
  · rw [star_sub, ps, qs]
  · rw [star_sub, star_one, star_add, ps, qs]
  · simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, pp, qq]
    abel
  · simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, pp, qq]
    abel

/-- Hermitian part of the diagonal block, before division by two. -/
theorem Spatial.realPart (a : Spatial h k) (q : ℝ) :
    let B := 1 + q • (h * (k - h))
    B + star B = (1 - q • (h * h)) + (1 - q • (h * h)) := by
  dsimp only
  rw [star_add, star_one, star_smul, star_trivial, star_mul, star_sub,
    a.hself, a.kself, mul_sub, sub_mul, a.anti]
  simp only [smul_sub, smul_neg]
  abel

/-- At either endpoint the very same cross block works. Its scalar
squared amplitude times the localized spatial factor is the service floor. -/
theorem Spatial.endpoints (a : Spatial h k) (hε : 0 ≤ ε) (small : ε ≤ 1) :
    let ℓ := √(1 - ε)
    4 / 9 * ℓ ^ 2 = 4 / 9 * (1 - ε) ∧
    step (1 + (1 - √ε) • (h * (k - h))) (ℓ • h) ∈ unitary (Matrix (Fin 2) (Fin 2) R) ∧
    step (1 + (1 + √ε) • (h * (k - h))) (ℓ • h) ∈ unitary (Matrix (Fin 2) (Fin 2) R) := by
  dsimp only
  refine ⟨by rw [Real.sq_sqrt (sub_nonneg.mpr small)], a.walk ?_, a.walk ?_⟩ <;>
    linarith only [Real.sq_sqrt (sub_nonneg.mpr small), Real.sq_sqrt hε]

end Endpoints
end Distinctions.OneReturn
