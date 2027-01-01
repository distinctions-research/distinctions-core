module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Four routes and a blank shutter

The selected route toggles a flag. We keep the eight orthogonal route and
flag vectors in a common real inner product space, which can include the
environment and measurement apparatus. Outcomes are orthogonal projections
on that space. A probe of a hidden record must commute with these projections.

At zero wrong outcomes, mean success at least one half forces a common stay
vector. We use this twice, first to compare missed records, then to bound the
cost of complete route dephasing for any such measurement. An explicit
measurement attains the bound with unrestricted access to the eight vectors
and one spare direction. A continuous adjustment of the marks gives a
small-noise upper bound for the specified mixture law.
-/

noncomputable section
namespace Distinctions.Observer.Shutter

open Finset
open scoped RealInnerProductSpace

abbrev Route := Fin 4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit vectors before and after toggling the flag on a given route. -/
structure Frame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  miss : Route → E
  hit : Route → E
  mm : ∀ i j, ⟪miss i, miss j⟫ = if i = j then 1 else 0
  hh : ∀ i j, ⟪hit i, hit j⟫ = if i = j then 1 else 0
  hm : ∀ i j, ⟪hit i, miss j⟫ = 0

variable (F : Frame E)

/-- Keep the selected branch and all three missed branches. -/
def signal (i : Route) : E :=
  (1 / 2 : ℝ) • (F.hit i + (∑ r, F.miss r) - F.miss i)

theorem miss_hit (i j : Route) : ⟪F.miss i, F.hit j⟫ = 0 := by
  rw [real_inner_comm, F.hm]

theorem signal_miss (i r : Route) :
    ⟪signal F i, F.miss r⟫ = 1 / 2 - (if i = r then 1 / 2 else 0) := by
  simp only [signal, real_inner_smul_left, inner_sub_left, inner_add_left,
    sum_inner, F.hm, F.mm, sum_ite_eq', mem_univ, if_true]
  split <;> ring

theorem signal_gram (i j : Route) :
    ⟪signal F i, signal F j⟫ = if i = j then 1 else 1 / 2 := by
  rw [signal, signal, real_inner_smul_left, real_inner_smul_right]
  simp only [inner_sub_left, inner_add_left, inner_sub_right, inner_add_right,
    sum_inner, inner_sum, F.hm, miss_hit, F.mm, F.hh,
    sum_sub_distrib, sum_ite_eq', sum_ite_eq, mem_univ, if_true, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  split <;> ring

/-- Four disjoint move outcomes. The orthogonal remainder is the stay outcome. -/
structure Readout (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  P : Route → E →ₗ[ℝ] E
  project : ∀ i x y, ⟪P i x, P i y⟫ = ⟪P i x, y⟫
  disjoint : ∀ i j, i ≠ j → ∀ x y, ⟪P i x, P j y⟫ = 0

variable (M : Readout E)

def Exact : Prop := ∀ i j, i ≠ j → M.P i (signal F j) = 0

def success (i : Route) : ℝ := ‖M.P i (signal F i)‖ ^ 2

/-- For exact readout, removal of the correct move leaves the stay vector. -/
def stay (i : Route) : E := signal F i - M.P i (signal F i)

theorem stay_sq (i : Route) : ‖stay F M i‖ ^ 2 = 1 - success F M i := by
  rw [stay, norm_sub_sq_real, real_inner_comm, ← M.project,
    real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (signal F i), signal_gram,
    if_pos rfl, success]
  ring

theorem stay_overlap (h : Exact F M) {i j : Route} (hne : i ≠ j) :
    ⟪stay F M i, stay F M j⟫ = 1 / 2 := by
  rw [stay, stay, inner_sub_left, inner_sub_right, inner_sub_right,
    signal_gram, if_neg hne, M.disjoint i j hne,
    ← M.project i, h i j hne, real_inner_comm (M.P j _), ← M.project j, h j i hne.symm]
  simp

theorem pair_bound (h : Exact F M) {i j : Route} (hne : i ≠ j) :
    success F M i + success F M j ≤ 1 := by
  have hs := sq_nonneg ‖stay F M i - stay F M j‖
  rw [norm_sub_sq_real, stay_sq, stay_sq, stay_overlap F M h hne] at hs
  linarith

/-- The pair bounds turn a mean requirement into equality on every input. -/
theorem success_eq_half (h : Exact F M) (half : 1 / 2 ≤ (∑ i, success F M i) / 4)
    (i : Route) : success F M i = 1 / 2 := by
  have upper (j : Route) : success F M j ≤ 1 / 2 := by
    have bound := sum_le_sum (s := univ.erase j) fun k hk =>
      pair_bound F M h (mem_erase.mp hk).1
    rw [sum_add_distrib, sum_erase_eq_sub (mem_univ j), sum_const, sum_const,
      card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin] at bound
    norm_num [nsmul_eq_mul] at bound
    linarith
  have total : ∑ j, success F M j = ∑ _j : Route, (1 / 2 : ℝ) := by
    refine le_antisymm (sum_le_sum fun j _ => upper j) ?_
    norm_num [Route]
    linarith
  exact (sum_eq_sum_iff_of_le fun j _ => upper j).mp total i (mem_univ _)

/-- At saturation the leftover amplitude is identical for all four jobs. -/
theorem common_stay (h : Exact F M) (half : 1 / 2 ≤ (∑ i, success F M i) / 4)
    (i j : Route) : stay F M i = stay F M j := by
  by_cases hij : i = j
  · rw [hij]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, stay_sq, stay_sq, stay_overlap F M h hij,
    success_eq_half F M h half, success_eq_half F M h half]
  ring

/-- A probe acting only on the hidden record respects the route and flag
blocks and commutes with each accessible outcome. No equality of the four
selected expectations is imposed. -/
structure Probe where
  B : E →ₗ[ℝ] E
  commute : ∀ i x, M.P i (B x) = B (M.P i x)
  mm : ∀ i j, ⟪F.miss i, B (F.miss j)⟫ =
    if i = j then ⟪F.miss i, B (F.miss i)⟫ else 0
  hh : ∀ i j, i ≠ j → ⟪F.hit i, B (F.hit j)⟫ = 0
  hm : ∀ i j, ⟪F.hit i, B (F.miss j)⟫ = 0
  mh : ∀ i j, ⟪F.miss i, B (F.hit j)⟫ = 0

variable (Q : Probe F M)

def record (i : Route) : ℝ := ⟪F.miss i, Q.B (F.miss i)⟫

theorem probe_overlap {i j : Route} (hij : i ≠ j) :
    4 * ⟪signal F i, Q.B (signal F j)⟫ =
      (∑ r, record F M Q r) - record F M Q i - record F M Q j := by
  have mm (a b : Route) :
      ⟪F.miss a, Q.B (F.miss b)⟫ = if a = b then record F M Q a else 0 := Q.mm a b
  rw [signal, signal, map_smul, real_inner_smul_left, real_inner_smul_right]
  simp only [map_sub, map_add, map_sum,
    inner_sub_left, inner_add_left,
    inner_sub_right, inner_add_right, sum_inner, inner_sum, mm, Q.hm, Q.mh, Q.hh i j hij,
    sum_ite_eq', sum_ite_eq, mem_univ, if_true, if_neg hij, sum_sub_distrib,
    sum_add_distrib, sum_const_zero]
  ring

theorem stay_probe_overlap (h : Exact F M) {i j : Route} (hij : i ≠ j) :
    ⟪stay F M i, Q.B (stay F M j)⟫ = ⟪signal F i, Q.B (signal F j)⟫ := by
  rw [stay, stay, map_sub, ← Q.commute, inner_sub_left, inner_sub_right, inner_sub_right,
    M.disjoint i j hij, ← M.project i, Q.commute i, h i j hij, map_zero,
    real_inner_comm (M.P j _), ← M.project j, h j i hij.symm]
  simp

/-- A single probe distinguishing two missed records rules out exact
half transfer. The statement quantifies over all probes with the given
commutation and block properties, without invoking a purification theorem. -/
theorem missed_records_equal (h : Exact F M)
    (half : 1 / 2 ≤ (∑ i, success F M i) / 4) (i j : Route) :
    record F M Q i = record F M Q j := by
  obtain ⟨k, hk, hkj⟩ := exists_mem_ne (s := univ.erase i) (by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    decide) j
  have hki := (mem_erase.mp hk).1
  have hi := probe_overlap F M Q hki
  have hj := probe_overlap F M Q hkj
  rw [← stay_probe_overlap F M Q h hki, common_stay F M h half i j] at hi
  rw [← stay_probe_overlap F M Q h hkj] at hj
  linarith

/-- Sum over jobs for route `r` and wrong announcement `i`, in units of
one branch weight. When `i = r` there are three missed branches. Otherwise
there are two missed branches and one selected branch. -/
def wrongWeight (r i : Route) : ℝ :=
  if i = r then 3 * ‖M.P i (F.miss r)‖ ^ 2
  else 2 * ‖M.P i (F.miss r)‖ ^ 2 + ‖M.P i (F.hit r)‖ ^ 2

/-- Average over four jobs, each with four equally weighted routes. -/
def dephasedWrong : ℝ := (∑ r, ∑ i, wrongWeight F M r i) / 16

/-- Count the wrong announcements directly in the route ensemble. -/
theorem wrongWeight_jobs (r i : Route) :
    wrongWeight F M r i =
      ∑ j ∈ univ.erase i, ‖M.P i (if j = r then F.hit r else F.miss r)‖ ^ 2 := by
  have term (j : Route) :
      ‖M.P i (if j = r then F.hit r else F.miss r)‖ ^ 2 =
        ‖M.P i (F.miss r)‖ ^ 2 +
          (if j = r then ‖M.P i (F.hit r)‖ ^ 2 - ‖M.P i (F.miss r)‖ ^ 2 else 0) := by
    split <;> ring
  simp only [term, sum_add_distrib, sum_const, sum_ite_eq',
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, mem_erase, mem_univ,
    and_true, nsmul_eq_mul, wrongWeight]
  by_cases hir : i = r
  · subst i
    norm_num
  · rw [if_neg hir, if_pos (Ne.symm hir)]
    norm_num
    ring

theorem dephased_wrong_by_job :
    dephasedWrong F M =
      (∑ i, ∑ j ∈ univ.erase i, ∑ r,
        ‖M.P i (if j = r then F.hit r else F.miss r)‖ ^ 2) / 16 := by
  rw [dephasedWrong, sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp_rw [wrongWeight_jobs]
  rw [sum_comm]

def dephasedSuccess (i : Route) : ℝ :=
  (‖M.P i (F.hit i)‖ ^ 2 + ∑ r ∈ univ.erase i, ‖M.P i (F.miss r)‖ ^ 2) / 4

def coherentWrong : ℝ :=
  (∑ i, ∑ j ∈ univ.erase i, ‖M.P i (signal F j)‖ ^ 2) / 4

/-- The mixture law is a premise of the noise model. -/
def mixedWrong (t : ℝ) : ℝ := (1 - t) * coherentWrong F M + t * dephasedWrong F M

def mixedSuccess (t : ℝ) (i : Route) : ℝ :=
  (1 - t) * success F M i + t * dephasedSuccess F M i

theorem wrongWeight_nonneg (r i : Route) : 0 ≤ wrongWeight F M r i := by
  unfold wrongWeight
  split <;> positivity

/-- Contract each projected missed branch against the correct move vector.
The common stay term makes the resulting scalar independent of the announced
route except for the single missing summand. -/
theorem miss_bound (h : Exact F M) (half : 1 / 2 ≤ (∑ i, success F M i) / 4)
    (r i : Route) :
    2 * (1 / 2 - ⟪stay F M r, F.miss r⟫ - (if i = r then 1 / 2 else 0)) ^ 2 ≤
      ‖M.P i (F.miss r)‖ ^ 2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (M.P i (signal F i)) (M.P i (F.miss r))) 2
  rw [sq_abs, M.project, mul_pow, ← success, success_eq_half F M h half] at hs
  have hi := congrArg (fun x => ⟪x, F.miss r⟫) (common_stay F M h half i r)
  change ⟪signal F i - M.P i (signal F i), F.miss r⟫ = ⟪stay F M r, F.miss r⟫ at hi
  rw [inner_sub_left, signal_miss] at hi
  rw [← hi]
  nlinarith only [hs]

theorem route_cost (h : Exact F M) (half : 1 / 2 ≤ (∑ i, success F M i) / 4)
    (r : Route) : 1 ≤ ∑ i, wrongWeight F M r i := by
  let d := 1 / 2 - ⟪stay F M r, F.miss r⟫
  have diag : 6 * (d - 1 / 2) ^ 2 ≤ wrongWeight F M r r := by
    have b := miss_bound F M h half r r
    rw [if_pos rfl] at b
    rw [wrongWeight, if_pos rfl]
    dsimp [d]
    linarith
  have off (i : Route) (hi : i ∈ univ.erase r) : 4 * d ^ 2 ≤ wrongWeight F M r i := by
    have b := miss_bound F M h half r i
    have hir := (mem_erase.mp hi).1
    rw [if_neg hir, sub_zero] at b
    rw [wrongWeight, if_neg hir]
    dsimp [d]
    linarith [sq_nonneg ‖M.P i (F.hit r)‖]
  have rest := sum_le_sum off
  rw [sum_const, card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin,
    sum_erase_eq_sub (mem_univ r)] at rest
  norm_num [nsmul_eq_mul] at rest
  calc
    1 ≤ 1 + (6 * d - 1) ^ 2 / 2 := le_add_of_nonneg_right (by positivity)
    _ = 6 * (d - 1 / 2) ^ 2 + 3 * (4 * d ^ 2) := by ring
    _ ≤ _ := (add_le_add diag rest).trans_eq (add_sub_cancel _ _)

/-- The dephased wrong probability of every ideal saturated readout is at
least a quarter. No covariance or rank restriction is needed. -/
theorem dephased_wrong_lower (h : Exact F M) (half : 1 / 2 ≤ (∑ i, success F M i) / 4) :
    1 / 4 ≤ dephasedWrong F M := by
  have cost := sum_le_sum (s := univ) fun r _ => route_cost F M h half r
  norm_num [Route] at cost
  unfold dephasedWrong
  linarith

/-- A positive fraction of complete dephasing forces an exact readout to
kill every missed component, even at arbitrarily small mixing weight. -/
theorem misses_vanish {t e : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (he : 0 ≤ e)
    (zero : (1 - t) * e + t * dephasedWrong F M = 0) (i r : Route) :
    M.P i (F.miss r) = 0 := by
  have hz : dephasedWrong F M ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ ht
    linarith [mul_nonneg (sub_nonneg.mpr ht') he]
  have hsum : (∑ s, ∑ j, wrongWeight F M s j) = 0 := by
    unfold dephasedWrong at hz
    exact le_antisymm (by linarith) (sum_nonneg fun s _ =>
      sum_nonneg fun j _ => wrongWeight_nonneg F M s j)
  have hr := (sum_eq_zero_iff_of_nonneg fun s _ =>
    sum_nonneg fun j _ => wrongWeight_nonneg F M s j).mp hsum r (mem_univ _)
  have hi := (sum_eq_zero_iff_of_nonneg fun j _ =>
    wrongWeight_nonneg F M r j).mp hr i (mem_univ _)
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  unfold wrongWeight at hi
  split at hi <;> linarith [sq_nonneg ‖M.P i (F.hit r)‖, sq_nonneg ‖M.P i (F.miss r)‖]

/-- With all missed components removed only the selected branch survives. -/
theorem zero_wrong_quarter {t e : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (he : 0 ≤ e)
    (zero : (1 - t) * e + t * dephasedWrong F M = 0) (i : Route) :
    success F M i = ‖M.P i (F.hit i)‖ ^ 2 / 4 ∧ success F M i ≤ 1 / 4 := by
  have vanish := misses_vanish F M ht ht' he zero i
  have eq : success F M i = ‖M.P i (F.hit i)‖ ^ 2 / 4 := by
    simp only [success, signal, map_smul, map_sub, map_add, map_sum, vanish,
      sum_const_zero, add_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num :
        (0 : ℝ) < 1 / 2)]
    ring
  refine ⟨eq, ?_⟩
  have hs := sq_nonneg ‖F.hit i - M.P i (F.hit i)‖
  rw [norm_sub_sq_real, real_inner_comm, ← M.project, real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq (F.hit i), F.hh, if_pos rfl] at hs
  linarith

/-- Even an arbitrarily small positive fraction of dephasing limits
success to one quarter on every job if the mixed error must vanish. -/
theorem mixed_zero_wrong_quarter {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (zero : mixedWrong F M t = 0) (i : Route) : mixedSuccess F M t i ≤ 1 / 4 := by
  have he : 0 ≤ coherentWrong F M :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have vanish := misses_vanish F M ht ht' he zero i
  obtain ⟨eq, upper⟩ := zero_wrong_quarter F M ht ht' he zero i
  have agree : dephasedSuccess F M i = success F M i := by
    simp [dephasedSuccess, vanish, eq]
  rw [mixedSuccess, agree, ← add_mul, sub_add_cancel, one_mul]
  exact upper

/-- The common correction to the four marks has equal inner product
with every selected branch. At zero shift it lies outside the eight input
modes and has squared length 1/18. -/
structure Shift (t : ℝ) where
  z : E
  length : ⟪z, z⟫ = 1 / 18 - t
  miss : ∀ i, ⟪z, F.miss i⟫ = 0
  hit : ∀ i, ⟪z, F.hit i⟫ = t

variable {t : ℝ} (A : Shift F t)

def mark (i : Route) : E :=
  (1 / 2 : ℝ) • (F.hit i - F.miss i) + (1 / 6 : ℝ) • (∑ r, F.miss r) + A.z

theorem mark_miss (i r : Route) :
    ⟪mark F A i, F.miss r⟫ = 1 / 6 - (if i = r then 1 / 2 else 0) := by
  simp only [mark, inner_add_left, real_inner_smul_left, inner_sub_left,
    sum_inner, F.hm, F.mm, A.miss, sum_ite_eq', mem_univ, if_true]
  split <;> ring

theorem mark_hit (i r : Route) :
    ⟪mark F A i, F.hit r⟫ = (if i = r then 1 / 2 else 0) + t := by
  simp only [mark, inner_add_left, real_inner_smul_left, inner_sub_left,
    sum_inner, F.hh, miss_hit, A.hit, sum_const_zero]
  split <;> ring

theorem mark_total (i : Route) : ⟪mark F A i, ∑ r, F.miss r⟫ = 1 / 6 := by
  simp only [inner_sum, mark_miss, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, sum_ite_eq, mem_univ, if_true]
  ring

theorem mark_signal (i j : Route) :
    ⟪mark F A i, signal F j⟫ = (if i = j then 1 / 2 else 0) + t / 2 := by
  rw [signal, real_inner_smul_right, inner_sub_right, inner_add_right,
    mark_hit, mark_total, mark_miss]
  split <;> ring

theorem mark_gram (i j : Route) :
    ⟪mark F A i, mark F A j⟫ = if i = j then 1 / 2 else 0 := by
  have hz : ⟪mark F A i, A.z⟫ = 1 / 18 - t / 2 := by
    rw [real_inner_comm]
    simp only [mark, inner_add_right, real_inner_smul_right, inner_sub_right,
      inner_sum, A.hit, A.miss, A.length, sum_const_zero]
    ring
  nth_rw 2 [mark]
  rw [inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_sub_right, mark_hit, mark_miss, mark_total, hz]
  split <;> ring

/-- Projection onto each of the four orthogonal marks. -/
def reader : Readout E where
  P i :=
    { toFun := fun x => (2 * ⟪mark F A i, x⟫) • mark F A i
      map_add' := by
        intros
        rw [inner_add_right, mul_add, add_smul]
      map_smul' := by
        intros
        rw [real_inner_smul_right, RingHom.id_apply, smul_smul, mul_left_comm] }
  project := by
    intro i x y
    change ⟪(_ : ℝ) • mark F A i, (_ : ℝ) • mark F A i⟫ = ⟪(_ : ℝ) • mark F A i, y⟫
    rw [real_inner_smul_left, real_inner_smul_right, mark_gram, if_pos rfl,
      real_inner_smul_left]
    ring
  disjoint := by
    intro i j hij x y
    change ⟪(_ : ℝ) • mark F A i, (_ : ℝ) • mark F A j⟫ = 0
    rw [real_inner_smul_left, real_inner_smul_right, mark_gram, if_neg hij]
    ring

theorem reader_apply (i : Route) (x : E) :
    (reader F A).P i x = (2 * ⟪mark F A i, x⟫) • mark F A i := rfl

theorem reader_weight (i : Route) (x : E) :
    ‖(reader F A).P i x‖ ^ 2 = 2 * ⟪mark F A i, x⟫ ^ 2 := by
  rw [reader_apply, ← real_inner_self_eq_norm_sq,
    real_inner_smul_left, real_inner_smul_right, mark_gram, if_pos rfl]
  ring

theorem reader_route_cost (r : Route) :
    ∑ i, wrongWeight F (reader F A) r i = 1 + 6 * t ^ 2 := by
  have weight (i : Route) : wrongWeight F (reader F A) r i =
      (1 / 9 + 2 * t ^ 2) + (if i = r then 5 / 9 - 2 * t ^ 2 else 0) := by
    simp only [wrongWeight, reader_weight, mark_hit, mark_miss]
    split <;> ring
  simp only [weight, sum_add_distrib, sum_ite_eq', mem_univ, if_true,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem reader_dephased : dephasedWrong F (reader F A) = 1 / 4 + 3 * t ^ 2 / 2 := by
  simp only [dephasedWrong, reader_route_cost, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem reader_coherent : coherentWrong F (reader F A) = 3 * t ^ 2 / 2 := by
  have wrong (i : Route) :
      ∑ j ∈ univ.erase i, ‖(reader F A).P i (signal F j)‖ ^ 2 = 3 * t ^ 2 / 2 := by
    calc
      _ = ∑ _j ∈ univ.erase i, t ^ 2 / 2 := by
        refine sum_congr rfl fun j hj => ?_
        rw [reader_weight, mark_signal, if_neg (mem_erase.mp hj).1.symm]
        ring
      _ = _ := by
        rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        norm_num [nsmul_eq_mul]
        ring
  simp only [coherentWrong, wrong, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The ideal readout achieves half success with no wrong moves and attains
the sharp quarter cost when tested on the dephased ensemble. This construction
uses the full input space and need not commute with a given hidden probe. -/
theorem optimal_attains (Z : Shift F 0) :
    Exact F (reader F Z) ∧ (∀ i, success F (reader F Z) i = 1 / 2) ∧
      dephasedWrong F (reader F Z) = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp [reader_apply, mark_signal, hij]
  · intro i
    rw [success, reader_weight, mark_signal, if_pos rfl]
    ring
  · rw [reader_dephased]
    ring

/-- Shift equally along the selected routes, compensating with the spare
direction to preserve the Gram matrix of the four marks. -/
def adjust (Z : Shift F 0) (ht : 0 ≤ t) (ht' : t ≤ 1 / 36) : Shift F t where
  z := t • (∑ r, F.hit r) + Real.sqrt (1 - 18 * t - 72 * t ^ 2) • Z.z
  length := by
    have hp : 0 ≤ 1 - 18 * t - 72 * t ^ 2 := by
      nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
    have hz : ⟪∑ r, F.hit r, Z.z⟫ = 0 := by
      rw [real_inner_comm]
      simp [inner_sum, Z.hit]
    have hu : ⟪∑ r, F.hit r, ∑ r, F.hit r⟫ = 4 := by
      simp [sum_inner, inner_sum, F.hh, Route]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, Z.length, hz, real_inner_comm _ Z.z, hu]
    nlinarith only [Real.sq_sqrt hp]
  hit := by
    intro i
    simp [inner_add_left, real_inner_smul_left, sum_inner, F.hh, Z.hit]
  miss := by
    intro i
    simp [inner_add_left, real_inner_smul_left, sum_inner, F.hm, Z.miss]

/-- An explicit upper bound at nonzero dephasing. The coherent correct
weight alone covers the target. Optimality among varying readouts as the
noise vanishes would additionally require a limiting argument. -/
theorem small_noise_construction (Z : Shift F 0) (ht : 0 ≤ t) (ht' : t ≤ 1 / 36) :
    ∃ N : Readout E, (∀ i, 1 / 2 ≤ mixedSuccess F N t i) ∧
      mixedWrong F N t = t / 4 + 3 * t ^ 2 / 2 := by
  let A := adjust F Z ht ht'
  refine ⟨reader F A, ?_, ?_⟩
  · intro i
    have pos : 0 ≤ dephasedSuccess F (reader F A) i := by
      exact div_nonneg (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
        (by norm_num)
    have base : 0 ≤ 1 - t - t ^ 2 := by
      nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
    rw [mixedSuccess, success, reader_weight, mark_signal, if_pos rfl]
    calc
      1 / 2 ≤ 1 / 2 + t * (1 - t - t ^ 2) / 2 := by
        exact le_add_of_nonneg_right (div_nonneg (mul_nonneg ht base) (by norm_num))
      _ = (1 - t) * (2 * (1 / 2 + t / 2) ^ 2) := by ring
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg ht pos)
  · rw [mixedWrong, reader_coherent, reader_dephased]
    ring

end Distinctions.Observer.Shutter
