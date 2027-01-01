module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two paths between adjacent anchors

The unweighted defect sees the two endpoints. Dividing out a positive
profile separates the scalar eigenvalue calculation from the vector
constraints on each edge. The final section optimizes the proposed
rate function independently of any spectral counting assumptions.
-/

noncomputable section
namespace Distinctions.Observer.ColdSupply

open Finset Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sum of the squared midpoint amplitudes over the two routes. -/
def transfer (W : E → E) (x y : E) : ℝ := ‖x+y‖^2 + ‖W x+y‖^2

/-- The first difference tests transport and the second tests the contact. -/
def defect (W : E → E) (x y : E) : ℝ := ‖x-y‖^2 + ‖W x-y‖^2

theorem edge (W : E → E) {x : E} (y : E) (h : ‖W x‖ = ‖x‖) :
    transfer W x y + defect W x y = 4*(‖x‖^2 + ‖y‖^2) := by
  simp only [transfer, defect, norm_add_sq_real, norm_sub_sq_real, h]
  ring

/-- The open-chain identity includes both endpoint masses even at size one. -/
theorem anchor_identity (x : ℕ → E) (W : ℕ → E → E)
    (h : ∀ i, ‖W i (x i)‖ = ‖x i‖) (B : ℕ) :
    8 * (∑ i ∈ range (B+1), ‖x i‖^2) -
        (∑ i ∈ range B, transfer (W i) (x i) (x (i+1))) =
      (∑ i ∈ range B, defect (W i) (x i) (x (i+1))) + 4*(‖x 0‖^2+‖x B‖^2) := by
  induction B with
  | zero => simp; ring
  | succ B ih =>
    rw [sum_range_succ _ (B+1),
      sum_range_succ (fun i => transfer (W i) (x i) (x (i+1))) B,
      sum_range_succ (fun i => defect (W i) (x i) (x (i+1))) B]
    linarith only [ih, edge (W B) (x (B+1)) (h B)]

/-- The weighted identity requires only norm preservation at the first vector. -/
theorem weighted_edge (W : E →ₗ[ℝ] E) {x : E} (y : E) (h : ‖W x‖ = ‖x‖) (u v : ℝ) :
    transfer W (u • x) (v • y) + u*v * defect W x y =
      2*u*(u+v)*‖x‖^2 + 2*v*(u+v)*‖y‖^2 := by
  simp only [transfer, defect, map_smul, norm_add_sq_real, norm_sub_sq_real,
    real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs,h]
  ring

/-- Put virtual sites on either side of the chain with opposite amplitudes.
The scalar three-term relation then works at the endpoints as well. -/
theorem weighted_identity (x : ℕ → E) (W : ℕ → E →ₗ[ℝ] E)
    (hw : ∀ i, ‖W i (x i)‖ = ‖x i‖) (B : ℕ) (h : ℕ → ℝ) (c : ℝ)
    (hl : h 0 = -h 1) (hr : h (B+2) = -h (B+1))
    (recurrence : ∀ i, h i + h (i+2) = 2*c*h (i+1)) :
    (4+4*c) * (∑ i ∈ range (B+1), ‖h (i+1) • x i‖^2) -
        (∑ i ∈ range B, transfer (W i) (h (i+1) • x i) (h (i+2) • x (i+1))) =
      ∑ i ∈ range B, h (i+1)*h (i+2) * defect (W i) (x i) (x (i+1)) := by
  let a i := 2*h (i+1)*(h (i+1)+h (i+2))*‖x i‖^2
  let b i := 2*h (i+1)*(h i+h (i+1))*‖x i‖^2
  have h₀ : b 0 = 0 := by simp [b, hl]
  have hB : a B = 0 := by simp [a, hr]
  have hi (i : ℕ) : (4+4*c)*‖h (i+1) • x i‖^2 = a i+b i := by
    dsimp [a,b]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      show h (i+2) = 2*c*h (i+1) - h i by linarith [recurrence i]]
    ring
  rw [sub_eq_iff_eq_add', mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ i ∈ range (B+1), (a i+b i) := sum_congr rfl fun i _ => hi i
    _ = ∑ i ∈ range B, (a i+b (i+1)) := by
      rw [sum_add_distrib, sum_range_succ a, sum_range_succ' b, h₀, hB,
        add_zero, add_zero, sum_add_distrib]
    _ = _ := sum_congr rfl fun i _ =>
      (weighted_edge (W i) (x (i+1)) (hw i) (h (i+1)) (h (i+2))).symm

/-- The half-step sine satisfies both virtual boundary conditions.
Its normalization cancels in the identity. -/
theorem sine_profile (B : ℕ) (θ κ : ℝ) (hθ : (B+1:ℝ)*θ = π) :
    let h := fun i : ℕ => κ * sin (((i:ℝ)-1/2)*θ)
    h 0 = -h 1 ∧ h (B+2) = -h (B+1) ∧
      ∀ i, h i + h (i+2) = 2*cos θ*h (i+1) := by
  dsimp
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · rw [show (0-1/2:ℝ)*θ = -((1-1/2)*θ) by ring, sin_neg, mul_neg]
  · rw [show ((B:ℝ)+2-1/2)*θ = π + θ/2 by linarith,
        show ((B:ℝ)+1-1/2)*θ = π - θ/2 by linarith, sin_add, sin_sub, sin_pi]
    ring
  · intro i
    rw [show ((i:ℝ)-1/2)*θ = ((i:ℝ)+1-1/2)*θ - θ by ring,
        show ((i:ℝ)+2-1/2)*θ = ((i:ℝ)+1-1/2)*θ + θ by ring, sin_sub, sin_add]
    ring

omit [InnerProductSpace ℝ E] in
theorem zero_defect (W : E → E) (x y : E) :
    defect W x y = 0 ↔ x = y ∧ W x = x := by
  unfold defect
  constructor
  · intro h
    have hh := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
    have h₁ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh.1))
    have h₂ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh.2))
    exact ⟨h₁,h₂.trans h₁.symm⟩
  · rintro ⟨rfl,h⟩
    simp [h]

/-- Saturation of the scalar bound is equivalent to copying one vector
along the chain and fixing it at each contact. -/
theorem sine_rigidity (x : ℕ → E) (W : ℕ → E →ₗ[ℝ] E)
    (hw : ∀ i, ‖W i (x i)‖ = ‖x i‖) (B : ℕ) (θ κ : ℝ)
    (hκ : 0 < κ) (hθ : (B+1:ℝ)*θ = π) :
    let h := fun i : ℕ => κ * sin (((i:ℝ)-1/2)*θ)
    (4+4*cos θ) * (∑ i ∈ range (B+1), ‖h (i+1) • x i‖^2) =
        (∑ i ∈ range B, transfer (W i) (h (i+1) • x i) (h (i+2) • x (i+1))) ↔
      ∀ i < B, x i = x (i+1) ∧ W i (x i) = x i := by
  intro h
  have ht : 0 < θ := pos_of_mul_pos_right (hθ.symm ▸ pi_pos : 0 < (B+1:ℝ)*θ) (by positivity)
  have hp (i : ℕ) (hi : i ≤ B) : 0 < h (i+1) := by
    apply mul_pos hκ
    apply sin_pos_of_pos_of_lt_pi
    · push_cast
      exact mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) i]) ht
    · rw [← hθ]
      apply mul_lt_mul_of_pos_right _ ht
      push_cast
      linarith [show (i:ℝ) ≤ B by exact_mod_cast hi]
  have hpos (i : ℕ) (hi : i ∈ range B) : 0 < h (i+1)*h (i+2) :=
    mul_pos (hp i (mem_range.mp hi).le) (hp (i+1) (mem_range.mp hi))
  obtain ⟨hl,hr,he⟩ := sine_profile B θ κ hθ
  rw [← sub_eq_zero, weighted_identity x W hw B h (cos θ) hl hr he,
    sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg (hpos i hi).le
      (show 0 ≤ defect (W i) (x i) (x (i+1)) by unfold defect; positivity))]
  constructor
  · intro hz i hi
    have hm := mem_range.mpr hi
    exact (zero_defect _ _ _).mp ((mul_eq_zero.mp (hz i hm)).resolve_left (hpos i hm).ne')
  · intro hz i hi
    exact mul_eq_zero_of_right _ ((zero_defect _ _ _).mpr (hz i (mem_range.mp hi)))

/-- Completing the square on the two components of the off-diagonal
Hamiltonian. Substitute s = √8 and z equal to the midpoint list. -/
theorem energy {s : ℝ} (hs : 0 < s) (m : ℝ) (y z : E) :
    s*(m+‖y‖^2) - 2*⟪y,z⟫ =
      s*‖y-s⁻¹ • z‖^2 + (s^2*m-‖z‖^2)/s := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_of_nonneg (inv_pos.mpr hs).le]
  field_simp
  ring

/-- Lost fraction x earns s per shortened site and pays u for the
inverse-square spectral penalty. In the crossover model s = log 4
and u is the rescaled inverse temperature times the spectral constant. -/
def rate (s u x : ℝ) : ℝ := x*s - u * (1/(1-x)^2 - 1)

variable {s u x y : ℝ}

/-- At and above the threshold the best exponent is zero. -/
theorem cold (hu : 0 ≤ u) (hc : s ≤ 2*u) (hx : 0 ≤ x) (hx' : x < 1) :
    rate s u x ≤ rate s u 0 := by
  have hp : 0 < 1-x := by linarith
  have hb : 2*x ≤ 1/(1-x)^2-1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 3-2*x by linarith)]
  simp only [rate, sub_zero, one_pow, div_one, sub_self, mul_zero, zero_mul]
  linarith only [mul_le_mul_of_nonneg_left hc hx, mul_le_mul_of_nonneg_left hb hu]

/-- Below the threshold an explicit interior point earns positive rate. -/
theorem warm (hs : 0 < s) (hu : 0 ≤ u) (hw : 2*u < s) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ 0 < rate s u x := by
  let x := (s-2*u)/(2*s)
  have hx : 0 < x := div_pos (sub_pos.mpr hw) (by positivity)
  have hx' : x < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hc : x * (2*s) = s-2*u := div_mul_cancel₀ _ (by positivity)
  refine ⟨x,hx,hx',?_⟩
  have hp : 0 < 1-x := by linarith
  apply pos_of_mul_pos_left _ (sq_nonneg (1-x))
  have he : rate s u x * (1-x)^2 = x^2 * (u+s*x) := by
    unfold rate
    field_simp
    linarith only [congrArg (fun z => x*z) hc]
  rw [he]
  positivity

/-- At the stationary point the difference factors as a positive weight
times a square. Thus the optimum is global and unique for positive s. -/
theorem optimal_gap (hx : x < 1) (hy : y < 1) (hc : 2*u = s*(1-y)^3) :
    rate s u y - rate s u x =
      s*(x-y)^2 * (2*(1-x)+(1-y)) / (2*(1-x)^2) := by
  have hp : 0 < 1-x := by linarith
  have hq : 0 < 1-y := by linarith
  rw [show u = s*(1-y)^3 / 2 by linarith]
  unfold rate
  field_simp
  ring

end Distinctions.Observer.ColdSupply
