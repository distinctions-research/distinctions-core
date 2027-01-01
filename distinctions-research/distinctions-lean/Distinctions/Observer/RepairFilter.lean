module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A filter that equalizes an ordinary stroke and a late stroke

The input vectors x and z represent the launch and the ordinary surviving
component. The late component is 2c z − x. The unit filter direction is
chosen by projecting z off the difference. The final budget argument uses
the two error certificates for the completed reader as hypotheses.
-/

noncomputable section

namespace Distinctions.Observer.RepairFilter

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {x z w y : E} {c η b e ε : ℝ}

/-- The difference between the two possible timings on a missed route. -/
def difference (c : ℝ) (x z : E) : E := (2*c - 1) • z - x

/-- Orthogonal projection onto the perpendicular space of w. -/
def project (w : E) : E →ₗ[ℝ] E where
  toFun v := v - (⟪w, v⟫ / ‖w‖^2) • w
  map_add' v u := by
    rw [inner_add_right, add_div, add_smul, add_sub_add_comm]
  map_smul' a v := by
    simp only [RingHom.id_apply, real_inner_smul_right, smul_sub, smul_smul, mul_div_assoc]

theorem project_apply (w v : E) : project w v = v - (⟪w, v⟫ / ‖w‖^2) • w := rfl

theorem perpendicular (hw : 0 < ‖w‖^2) (v : E) : ⟪w, project w v⟫ = 0 := by
  rw [project_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hw.ne', sub_self]

theorem project_fixed (h : ⟪w, z⟫ = 0) : project w z = z := by
  simp [project_apply, h]

/-- A linear readout killing the difference acts identically on both inputs. -/
theorem equalize (A : E →ₗ[ℝ] E) (h : A (difference c x z) = 0) :
    A ((2*c) • z - x) = A z := by
  apply sub_eq_zero.mp
  rw [← map_sub, sub_right_comm]
  simpa only [difference, sub_smul, one_smul] using h

theorem project_equal (hw : 0 < ‖difference c x z‖^2) :
    project (difference c x z) ((2*c) • z - x) = project (difference c x z) z := by
  apply equalize
  rw [project_apply, real_inner_self_eq_norm_sq, div_self hw.ne', one_smul, sub_self]

theorem energy (hw : 0 < ‖w‖^2) (v : E) :
    ‖project w v‖ ^ 2 * ‖w‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪w, v⟫ ^ 2 := by
  rw [project_apply, norm_sub_sq_real, real_inner_smul_right, real_inner_comm w v,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hn : ‖w‖ ≠ 0 := by intro h; simp [h] at hw
  field_simp
  ring

/-- Squared norm of the timing difference. -/
def denominator (c η : ℝ) : ℝ := 1 - 2*c*(2*c - 1) + (2*c - 1)^2 * η

def retained (c η : ℝ) : ℝ := (η - c^2) / denominator c η

theorem denominator_pos (h : c^2 < η) : 0 < denominator c η := by
  have he : denominator c η * η = ((2*c - 1)*η - c)^2 + (η - c^2) := by
    unfold denominator
    ring
  have hη := (sq_nonneg c).trans_lt h
  exact pos_of_mul_pos_left (he.symm ▸ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr h)))
    hη.le

theorem difference_sq (hx : ‖x‖ = 1) (hz : ‖z‖^2 = η) (hg : ⟪x, z⟫ = c) :
    ‖difference c x z‖^2 = denominator c η := by
  rw [difference, norm_sub_sq_real, real_inner_smul_left, real_inner_comm x z,
    hg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hz, hx, denominator]
  ring

/-- The projection loses exactly the component parallel to the timing difference. -/
theorem projection_formula (hx : ‖x‖ = 1) (hz : ‖z‖^2 = η) (hg : ⟪x, z⟫ = c)
    (h : c^2 < η) : ‖project (difference c x z) z‖^2 = retained c η := by
  have hd := denominator_pos h
  have he := energy (show 0 < ‖difference c x z‖^2 by rw [difference_sq hx hz hg]; exact hd) z
  have hf : ⟪difference c x z, z⟫ = (2*c - 1)*η - c := by
    rw [difference, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hz, hg]
  rw [difference_sq hx hz hg, hz, hf] at he
  rw [retained, eq_div_iff hd.ne', he, denominator]
  ring

/-- Optimality within this equalization problem. Every contractive linear
map with the same output at both timings factors through the projection. -/
theorem retained_upper {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →ₗ[ℝ] F) (ha : ∀ v, ‖A v‖ ≤ ‖v‖)
    (he : A ((2*c) • z - x) = A z)
    (hx : ‖x‖ = 1) (hz : ‖z‖^2 = η) (hg : ⟪x, z⟫ = c) (h : c^2 < η) :
    ‖A z‖^2 ≤ retained c η := by
  have hw : A (difference c x z) = 0 := by
    rw [difference, sub_smul, one_smul, sub_right_comm, map_sub, he, sub_self]
  have hp : A (project (difference c x z) z) = A z := by
    rw [project_apply, map_sub, map_smul, hw, smul_zero, sub_zero]
  rw [← projection_formula hx hz hg h, ← hp]
  exact pow_le_pow_left₀ (norm_nonneg _) (ha _) 2

/-- Send the accepted direction y back to the launch direction x. -/
def accept (x y : E) : E →ₗ[ℝ] E where
  toFun v := ⟪y, v⟫ • x
  map_add' v u := by rw [inner_add_right, add_smul]
  map_smul' a v := by simp only [RingHom.id_apply, real_inner_smul_right, smul_smul]

theorem accept_apply (x y v : E) : accept x y v = ⟪y, v⟫ • x := rfl

/-- The rejected projection completes the filter with a stay outcome. -/
theorem completion (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (v : E) :
    ‖accept x y v‖^2 + ‖project y v‖^2 = ‖v‖^2 := by
  have h := energy (show 0 < ‖y‖^2 by rw [hy]; norm_num) v
  rw [hy] at h
  rw [accept_apply, norm_smul, Real.norm_eq_abs, hx, mul_one, sq_abs]
  linarith

/-- A unit vector in the projected direction realizes the full projected norm. -/
theorem unit_direction (hw : 0 < ‖w‖^2) (hp : 0 < ‖project w z‖^2) :
    ∃ y : E, ‖y‖ = 1 ∧ ⟪y, w⟫ = 0 ∧ ⟪y, z⟫ = ‖project w z‖ := by
  have hn : ‖project w z‖ ≠ 0 := by intro h; simp [h] at hp
  have hy : ⟪project w z, w⟫ = 0 := by rw [real_inner_comm, perpendicular hw]
  have hi : ⟪project w z, z⟫ = ‖project w z‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rhs; rw [project_apply]
    rw [inner_sub_right, real_inner_smul_right, hy, mul_zero, sub_zero]
  refine ⟨‖project w z‖⁻¹ • project w z, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]
  · rw [real_inner_smul_left, hy, mul_zero]
  · rw [real_inner_smul_left, hi, sq, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Both timings yield the same accepted vector. Its weight is the full
retained fraction and the accepted direction maps to the launch. -/
theorem filter_exists (hx : ‖x‖ = 1) (hz : ‖z‖^2 = η) (hg : ⟪x, z⟫ = c)
    (h : c^2 < η) :
    ∃ y : E, ‖y‖ = 1 ∧ ⟪y, difference c x z⟫ = 0 ∧ accept x y y = x ∧
      accept x y ((2*c) • z - x) = accept x y z ∧
      ‖accept x y z‖^2 = retained c η := by
  have hw : 0 < ‖difference c x z‖^2 := by
    rw [difference_sq hx hz hg]
    exact denominator_pos h
  have hf := projection_formula hx hz hg h
  have hp : 0 < ‖project (difference c x z) z‖^2 := by
    rw [hf, retained]
    exact div_pos (sub_pos.mpr h) (denominator_pos h)
  obtain ⟨y, hy, ho, he⟩ := unit_direction hw hp
  refine ⟨y, hy, ho, ?_, equalize _ ?_, ?_⟩
  · rw [accept_apply, real_inner_self_eq_norm_sq, hy, one_pow, one_smul]
  · rw [accept_apply, ho, zero_smul]
  · rw [accept_apply, norm_smul, Real.norm_eq_abs, he, abs_of_nonneg (norm_nonneg _),
      hx, mul_one, hf]

/-- Realize the input data in two real dimensions. Complex numbers here
are just the real plane with orthonormal directions 1 and i. -/
def plane (c η : ℝ) : ℂ :=
  c • (1 : ℂ) + Real.sqrt (η - c^2) • Complex.I

theorem plane_data (h : c^2 ≤ η) :
    ‖plane c η‖^2 = η ∧ ⟪(1 : ℂ), plane c η⟫ = c := by
  have ho : ⟪(1 : ℂ), Complex.I⟫ = 0 := by simp
  constructor
  · rw [plane, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_I, norm_one,
      mul_one, mul_one, sq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.mpr h)]
    ring
  · rw [plane, inner_add_right, real_inner_smul_right, real_inner_smul_right, ho,
      real_inner_self_eq_norm_sq, norm_one]
    ring

/-- A uniform strict threshold throughout a finite interval of hit rates. -/
theorem above_half (hc : 0 < c) (hc2 : c^2 = 2/3) (hb₀ : 0 ≤ b) (hb : b ≤ 1/8) :
    1 / 2 < retained c (1 - b) := by
  have h : 4/5 < c := by nlinarith
  have hd := denominator_pos (show c^2 < 1 - b by linarith)
  apply (lt_div_iff₀ hd).mpr
  unfold denominator
  linarith only [hc2, h, hb, mul_nonneg (sq_nonneg (2*c - 1)) hb₀]

/-- The selected hit contributes one unit in a separate mode. The surviving
misses give the same accepted vector at either timing. -/
theorem plane_filter (hc : 0 < c) (hc2 : c^2 = 2/3) (hb₀ : 0 < b) (hb : b ≤ 1/8) :
    let z := plane c (1 - b)
    ∃ y : ℂ, ‖y‖ = 1 ∧ ⟪y, difference c 1 z⟫ = 0 ∧
      accept 1 y y = 1 ∧ accept 1 y ((2*c) • z - 1) = accept 1 y z ∧
      ‖accept 1 y z‖^2 = retained c (1 - b) ∧
      1/2 < (1 + ‖accept 1 y z‖^2) / 3 ∧
      ∀ v, ‖accept 1 y v‖^2 + ‖project y v‖^2 = ‖v‖^2 := by
  have h : c^2 < 1 - b := by linarith
  obtain ⟨hz, hg⟩ := plane_data h.le
  obtain ⟨y, hy, ho, ha, he, hw⟩ := filter_exists (norm_one (α := ℂ)) hz hg h
  refine ⟨y, hy, ho, ha, he, hw, ?_, completion norm_one hy⟩
  rw [hw]
  linarith only [above_half hc hc2 hb₀.le hb]

/-- Use the larger of the two hit rates affordable by a single budget. -/
def rate (e ε : ℝ) : ℝ := max (9*e/11) (ε/4)

theorem rate_bounds (he : 0 ≤ e) (hε : 0 ≤ ε) (ht : 0 < e + ε) (hs : e + ε ≤ 1/8) :
    0 < rate e ε ∧ rate e ε ≤ 1/8 ∧ 1 / rate e ε ≤ (47/9) / (e + ε) := by
  have h₁ : 9*e/11 ≤ rate e ε := le_max_left _ _
  have h₂ : ε/4 ≤ rate e ε := le_max_right _ _
  have hp : 0 < rate e ε := by linarith
  refine ⟨hp, max_le (by linarith) (by linarith), ?_⟩
  exact (div_le_div_iff₀ hp ht).mpr (by linarith)

theorem movement_axis (he : 0 < e) : 1 / rate e 0 = (11/9) / e := by
  rw [rate, zero_div, max_eq_left (by positivity)]
  field_simp

theorem disturbance_axis (hε : 0 < ε) : 1 / rate 0 ε = 4 / ε := by
  rw [rate, mul_zero, zero_div, max_eq_right (by positivity)]
  field_simp

/-- For the test-preserving implementation suppose the wrong-address map
kills the clean component. The two ready branches are orthogonal and the
late stroke multiplies one of them by 2c. Both timings obey one bound. -/
theorem ready_error {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →ₗ[ℝ] F) (ha : ∀ v, ‖A v‖ ≤ ‖v‖)
    (ordinary late u v : E) (ho : A ordinary = 0) (hl : A late = 0)
    (hu : ‖u‖^2 ≤ b / 3) (hv : ‖v‖^2 ≤ b / 3) (huv : ⟪u, v⟫ = 0)
    (hc2 : c^2 = 2/3) :
    ‖A (ordinary + (u + v))‖^2 ≤ (1 + 4*c^2)*b/3 ∧
    ‖A (late + (u + (2*c) • v))‖^2 ≤ (1 + 4*c^2)*b/3 := by
  rw [map_add A ordinary, ho, zero_add, map_add A late, hl, zero_add, hc2]
  constructor
  · refine (pow_le_pow_left₀ (norm_nonneg _) (ha _) 2).trans ?_
    rw [norm_add_sq_real, huv]
    linarith [sq_nonneg ‖u‖]
  · refine (pow_le_pow_left₀ (norm_nonneg _) (ha _) 2).trans ?_
    rw [norm_add_sq_real, real_inner_smul_right, huv, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, mul_pow, hc2]
    linarith

/-- On the two plane labels the second test has diagonal b, 1−b and
off-diagonal √(b(1−b)). Subtracting the first test changes the second
diagonal entry to −b. Its squared norm on every input is b times the
input weight. -/
theorem probe_distance (hb : 0 ≤ b) (hu : b ≤ 1) (u v : E) :
    let a := Real.sqrt (b * (1 - b))
    ‖b • u + a • v‖^2 + ‖a • u - b • v‖^2 = b * (‖u‖^2 + ‖v‖^2) := by
  intro a
  have ha : a^2 = b * (1 - b) := Real.sq_sqrt (mul_nonneg hb (sub_nonneg.mpr hu))
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, real_inner_smul_left, real_inner_smul_right, ha]
  ring

/-- An isometric completion preserving P exactly has a small defect for Q
when the two tests are close on both input and output. For an input with a
certain Q answer this defect is the amplitude of a flipped answer. -/
theorem other_test {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : E →ₗᵢ[ℝ] F) (P Q : E →ₗ[ℝ] E) (P' Q' : F →ₗ[ℝ] F)
    (h : ∀ x, K (P x) = P' (K x))
    (hin : ∀ x, ‖Q x - P x‖^2 ≤ b * ‖x‖^2)
    (hout : ∀ x, ‖Q' x - P' x‖^2 ≤ b * ‖x‖^2) (v : E) :
    ‖K (Q v) - Q' (K v)‖^2 ≤ 4*b*‖v‖^2 := by
  have hi := hin v
  have ho := hout (K v)
  rw [K.norm_map] at ho
  have hsum := norm_sub_le_norm_sub_add_norm_sub (K (Q v)) (K (P v)) (Q' (K v))
  rw [← map_sub, K.norm_map, h v, norm_sub_rev (P' (K v))] at hsum
  have hp := pow_le_pow_left₀ (norm_nonneg _) hsum 2
  nlinarith only [hp, hi, ho, sq_nonneg (‖Q v - P v‖ - ‖Q' (K v) - P' (K v)‖)]

/-- With a common hit probability b, the first implementation preserves
both tests. The second makes no wrong moves. Completing the reader and
establishing these error bounds are separate obligations. -/
structure Certificates (c b wrongA flipA wrongB flipB : ℝ) : Prop where
  wrong_A : wrongA ≤ (1 + 4*c^2)*b/3
  flip_A : flipA = 0
  wrong_B : wrongB = 0
  flip_B : flipB ≤ 4*b

theorem choose_reader (hc2 : c^2 = 2/3) (he : 0 ≤ e) (hε : 0 ≤ ε)
    {wrongA flipA wrongB flipB : ℝ}
    (h : Certificates c (rate e ε) wrongA flipA wrongB flipB) :
    (wrongA ≤ e ∧ flipA ≤ ε) ∨ (wrongB ≤ e ∧ flipB ≤ ε) := by
  obtain ⟨ha, ha', hb, hb'⟩ := h
  rw [hc2] at ha
  rcases max_choice (9*e/11) (ε/4) with h | h
  · rw [rate, h] at ha
    exact Or.inl ⟨by linarith, ha'.trans_le hε⟩
  · rw [rate, h] at hb'
    exact Or.inr ⟨hb.trans_le he, by linarith⟩

/-- The stay amplitude for the blank-route decoder. The three accepted
outputs are obtained by subtracting each input from this same amplitude. -/
def stay (u v w : E) : E := (1/2 : ℝ) • (u + v + w)

/-- Energy conservation for the inverse of the three-route incidence
matrix, completed by the stay amplitude. -/
theorem decoder_energy (u v w : E) :
    let s := stay u v w
    ‖s - u‖^2 + ‖s - v‖^2 + ‖s - w‖^2 + ‖s‖^2 = ‖u‖^2 + ‖v‖^2 + ‖w‖^2 := by
  intro s
  have he : (2 : ℝ) • s = u + v + w := by
    unfold s stay
    rw [smul_smul]
    norm_num
  have hi : ⟪s, u⟫ + ⟪s, v⟫ + ⟪s, w⟫ = 2*‖s‖^2 := by
    rw [← inner_add_right, ← inner_add_right, ← he, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  linarith only [hi]

/-- Name the selected route first. Two equal blank amplitudes produce
only its correct output, including when the second one is late. -/
theorem decoder_correct {u v : E} (h : u = v) :
    let s := stay 0 u v
    s - 0 = u ∧ s - u = 0 ∧ s - v = 0 := by
  subst v
  have hs : stay 0 u u = u := by
    rw [stay, zero_add, ← two_smul ℝ, smul_smul]
    norm_num
  simp [hs]

/-- For a constant conditional hit rate, summing the survival probabilities
over local attempt counts gives exactly the reciprocal rate. -/
theorem survival_mean (hb : 0 < b) (hu : b ≤ 1) :
    (∑' n : ℕ, (1 - b)^n) = 1/b := by
  rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hu) (by linarith), sub_sub_cancel, one_div]

/-- A finite inverse-error upper estimate for the two certified completions.
The filter and blank-route amplitudes are explicit. The final implication
selects one of the completions once their respective error bounds hold. -/
theorem inverse_upper (hc : 0 < c) (hc2 : c^2 = 2/3)
    (he : 0 ≤ e) (hε : 0 ≤ ε) (ht : 0 < e + ε) (hs : e + ε ≤ 1/8) :
    let b := rate e ε
    let z := plane c (1 - b)
    0 < b ∧ b ≤ 1/8 ∧
    (∑' n : ℕ, (1 - b)^n) ≤ (47/9) / (e + ε) ∧
    (∃ y : ℂ, ‖y‖ = 1 ∧ ⟪y, difference c 1 z⟫ = 0 ∧
      accept 1 y ((2*c) • z - 1) = accept 1 y z ∧
      ‖accept 1 y z‖^2 = retained c (1 - b) ∧
      1/2 < (1 + ‖accept 1 y z‖^2)/3) ∧
    ∀ wrongA flipA wrongB flipB, Certificates c b wrongA flipA wrongB flipB →
      (wrongA ≤ e ∧ flipA ≤ ε) ∨ (wrongB ≤ e ∧ flipB ≤ ε) := by
  obtain ⟨hb, hu, hμ⟩ := rate_bounds he hε ht hs
  obtain ⟨y, hy, ho, _, htiming, hweight, hservice, _⟩ := plane_filter hc hc2 hb hu
  refine ⟨hb, hu, ?_, ⟨y, hy, ho, htiming, hweight, hservice⟩, fun _ _ _ _ =>
    choose_reader hc2 he hε⟩
  exact (survival_mean hb (by linarith)).trans_le hμ

end Distinctions.Observer.RepairFilter
