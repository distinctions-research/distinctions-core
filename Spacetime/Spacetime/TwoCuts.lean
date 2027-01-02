module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Distance from two signed event records

Conditional ensemble for strict successful swaps. Each event pins one occupied
and one empty site. Permute the remaining population uniformly. The two
adjusted levels count occupied sites in nested subsets, plus arbitrary
integration constants. At a left event the second level also counts the pinned
one. No joint sample across event types is needed.

`Equilibrium.stationary` verifies the generator balance and
`Equilibrium.event_law` derives the conditional ensemble. The line theorem
`Equilibrium.line_distance` starts with these equilibrium flux averages.
`History.integrated` and `History.adjusted` separately verify the signed
record identities along any finite path. No mixing-time, ergodic convergence
or finite-log accuracy bound is claimed.
-/

@[expose] public section
noncomputable section

namespace TwoCuts
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Uniform average over placements of the remaining letters. -/
def avg (f : Equiv.Perm α → ℝ) : ℝ :=
  (∑ σ, f σ) / Fintype.card (Equiv.Perm α)

private theorem avg_const (a : ℝ) : avg (α := α) (fun _ => a) = a := by
  have h : (Fintype.card (Equiv.Perm α) : ℝ) ≠ 0 := by positivity
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

private theorem avg_sum {β : Type*} (S : Finset β) (f : β → Equiv.Perm α → ℝ) :
    (∑ i ∈ S, avg (f i)) = avg (fun σ => ∑ i ∈ S, f i σ) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

private theorem avg_perm (τ : Equiv.Perm α) (f : Equiv.Perm α → ℝ) :
    avg (fun σ => f (σ * τ)) = avg f := by
  unfold avg
  rw [show (∑ σ, f (σ * τ)) = ∑ σ, f σ from Equiv.sum_comp (Equiv.mulRight τ) f]

/-- The occupied set before the random permutation is A. -/
def bit (A : Finset α) (i : α) (σ : Equiv.Perm α) : ℝ := if σ i ∈ A then 1 else 0

def count (A S : Finset α) (σ : Equiv.Perm α) : ℝ := ∑ i ∈ S, bit A i σ

def density (A : Finset α) : ℝ := (A.card : ℝ) / Fintype.card α

theorem fixed_total (A : Finset α) (σ : Equiv.Perm α) :
    (∑ i, bit A i σ) = (A.card : ℝ) := by
  unfold bit
  rw [Equiv.sum_comp σ (fun x => if x ∈ A then (1 : ℝ) else 0)]
  simp

theorem mean_bit (A : Finset α) (i : α) : avg (bit A i) = density A := by
  have h (j : α) : avg (bit A j) = avg (bit A i) := by
    have he := avg_perm (Equiv.swap i j) (bit A i)
    unfold bit at he ⊢
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using he
  have hsum := avg_sum univ (bit A)
  simp only [h, sum_const, card_univ, nsmul_eq_mul, fixed_total, avg_const] at hsum
  let : Nonempty α := ⟨i⟩
  exact (eq_div_iff (by positivity : (Fintype.card α : ℝ) ≠ 0)).mpr ((mul_comm _ _).trans hsum)

theorem mean_count (A S : Finset α) : avg (count A S) = S.card * density A := by
  unfold count
  rw [← avg_sum S (bit A)]
  simp [mean_bit]

omit [Fintype α] in
private theorem sum_one (S : Finset α) (f : α → ℝ) (i : α) (hi : i ∈ S)
    (a b : ℝ) (ha : f i = a) (hb : ∀ j, j ≠ i → f j = b) :
    (∑ j ∈ S, f j) = a + (S.card - 1 : ℝ) * b := by
  have h (j : α) : f j = (if j = i then a - b else 0) + b := by
    by_cases e : j = i
    · simp [e, ha]
    · simp [e, hb j e]
  simp only [h, sum_add_distrib, sum_ite_eq', hi, ite_true, sum_const, nsmul_eq_mul]
  ring

theorem mean_pair (A : Finset α) (i j : α) (hne : j ≠ i) :
    avg (fun σ => bit A i σ * bit A j σ) =
      density A * (A.card - 1 : ℝ) / (Fintype.card α - 1 : ℝ) := by
  let f (k : α) (σ : Equiv.Perm α) := bit A i σ * bit A k σ
  have diag : avg (f i) = density A := by
    have hf : f i = bit A i := by
      funext σ
      simp [f, bit]
    rw [hf, mean_bit]
  have off (k : α) (h : k ≠ i) : avg (f k) = avg (f j) := by
    simpa only [f, bit, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hne.symm h.symm] using avg_perm (Equiv.swap j k) (f j)
  have hsum := sum_one univ (fun k => avg (f k)) i (mem_univ _) _ _ diag off
  rw [avg_sum, card_univ] at hsum
  have heq : avg (fun σ => ∑ k, f k σ) = density A * A.card := by
    simp only [f, ← mul_sum, fixed_total, ← mean_bit A i]
    unfold avg
    rw [← sum_mul]
    ring
  rw [heq] at hsum
  have hm : (1 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr ⟨j,i,hne⟩
  apply (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hm))).mpr
  change avg (f j) * _ = _
  linarith

theorem joint_count (A S T : Finset α) (hST : S ⊆ T) :
    avg (fun σ => count A S σ * count A T σ) =
      S.card * (density A + (T.card - 1 : ℝ) *
        (density A * (A.card - 1 : ℝ) / (Fintype.card α - 1 : ℝ))) := by
  let f (i j : α) (σ : Equiv.Perm α) := bit A i σ * bit A j σ
  have h (i : α) (hi : i ∈ S) :
      avg (fun σ => ∑ j ∈ T, f i j σ) = density A + (T.card - 1 : ℝ) *
        (density A * (A.card - 1 : ℝ) / (Fintype.card α - 1 : ℝ)) := by
    rw [← avg_sum T (f i)]
    apply sum_one T _ i (hST hi)
    · have hf : f i i = bit A i := by funext σ; simp [f, bit]
      rw [hf, mean_bit]
    · exact mean_pair A i
  simp only [count, sum_mul]
  simp only [mul_sum]
  change avg (fun σ => ∑ i ∈ S, ∑ j ∈ T, f i j σ) = _
  rw [← avg_sum S (fun i σ => ∑ j ∈ T, f i j σ), sum_congr rfl h, sum_const, nsmul_eq_mul]

def cov (f g : Equiv.Perm α → ℝ) : ℝ := avg (fun σ => f σ * g σ) - avg f * avg g

private theorem avg_offset (f : Equiv.Perm α → ℝ) (u : ℝ) :
    avg (fun σ => f σ + u) = avg f + u := by
  calc
    _ = avg f + avg (α := α) (fun _ => u) := by
      simp only [avg, sum_add_distrib, add_div]
    _ = _ := by rw [avg_const]

theorem cov_offset (f g : Equiv.Perm α → ℝ) (u v : ℝ) :
    cov (fun σ => f σ + u) (fun σ => g σ + v) = cov f g := by
  have h : avg (fun σ => (f σ + u) * (g σ + v)) =
      avg (fun σ => f σ * g σ) + avg f * v + u * avg g + u * v := by
    simp only [add_mul, mul_add, ← add_assoc]
    rw [avg_offset]
    simp only [avg, sum_add_distrib, ← sum_mul, ← mul_sum]
    ring
  unfold cov
  rw [h, avg_offset, avg_offset]
  ring

def noise (r : ℝ) : ℝ := r * (1-r)

def factor (r m : ℝ) : ℝ := noise r / (m-1)

/-- Covariance of two nested counts, derived by averaging over actual permutations. -/
theorem cov_nested (A S T : Finset α) (hST : S ⊆ T) (hm : 1 < Fintype.card α) :
    cov (count A S) (count A T) =
      factor (density A) (Fintype.card α) * S.card * (Fintype.card α - T.card : ℝ) := by
  have hm' : (1 : ℝ) < Fintype.card α := by exact_mod_cast hm
  have hm0 : (Fintype.card α : ℝ) ≠ 0 := by linarith
  have hm1 : (Fintype.card α - 1 : ℝ) ≠ 0 := by linarith
  rw [cov, joint_count A S T hST, mean_count, mean_count]
  unfold factor noise density
  field_simp
  ring

/-- Four statistics available in each conditional ensemble. -/
structure Reading where
  first : ℝ
  V : ℝ
  W : ℝ
  C : ℝ

def observe (X Y : Equiv.Perm α → ℝ) : Reading :=
  ⟨avg X, cov X X, cov Y Y, cov X Y⟩

def sample (A S T : Finset α) (u v : ℝ) :=
  observe (fun σ => count A S σ + u) (fun σ => count A T σ + v)

/-- x, y denote sizes of the two nested subsets in a single event sample. -/
def profile (r m x y u : ℝ) : Reading :=
  ⟨x * r + u, factor r m * x * (m-x), factor r m * y * (m-y), factor r m * x * (m-y)⟩

theorem sample_eq (A S T : Finset α) (u v : ℝ) (hST : S ⊆ T) (hm : 1 < Fintype.card α) :
    sample A S T u v = profile (density A) (Fintype.card α) S.card T.card u := by
  unfold sample observe profile
  rw [avg_offset, mean_count, cov_offset, cov_offset, cov_offset,
    cov_nested A S S subset_rfl hm, cov_nested A T T subset_rfl hm,
    cov_nested A S T hST hm]

/-- Difference of the first-coordinate residuals in the right and left samples. -/
def correction (L R : Reading) := (R.V - R.C) - (L.V - L.C)

/-- Use either conditional reading P whose covariance is nonzero. -/
def estimate (L R P : Reading) : ℝ :=
  1 + (P.V * P.W / P.C - P.C - correction L R) / noise (R.first - L.first)

private theorem schur (r m x y u : ℝ) (h : (profile r m x y u).C ≠ 0) :
    let P := profile r m x y u
    P.V * P.W / P.C - P.C = factor r m * m * (y-x) := by
  dsimp only [profile] at *
  apply (sub_eq_iff_eq_add).mpr
  apply (div_eq_iff h).mpr
  ring

theorem correction_eq (r m x y u : ℝ) :
    correction (profile r m x y u) (profile r m (x+1) (y+1) u) = factor r m * (y-x) := by
  unfold correction profile
  dsimp
  ring

theorem profile_inversion (r m x y u : ℝ) (hm : 1 < m) (P : Reading)
    (h : P = profile r m x y u ∨ P = profile r m (x+1) (y+1) u) (hc : P.C ≠ 0) :
    estimate (profile r m x y u) (profile r m (x+1) (y+1) u) P = 1 + (y-x) := by
  have hmean : (profile r m (x+1) (y+1) u).first - (profile r m x y u).first = r := by
    dsimp [profile]
    ring
  have hd : noise r ≠ 0 := by
    intro hz
    apply hc
    rcases h with rfl | rfl <;> simp [profile, factor, hz]
  have hm' : m-1 ≠ 0 := by linarith
  have hs : P.V * P.W / P.C - P.C = factor r m * m * (y-x) := by
    rcases h with rfl | rfl
    · exact schur _ _ _ _ _ hc
    · simpa only [add_sub_add_right_eq_sub] using schur _ _ _ _ _ hc
  rw [estimate, hmean, correction_eq, hs]
  unfold factor
  field_simp

/-- Put m = n−2. For pivot indices i < j, the four subset sizes are
i−1, j−2, i, j−1. Sectors of size zero are allowed. -/
structure Layout (α : Type*) [Fintype α] where
  S : Finset α
  T : Finset α
  U : Finset α
  Z : Finset α
  left_nested : S ⊆ T
  right_nested : U ⊆ Z
  first_step : U.card = S.card + 1
  second_step : Z.card = T.card + 1
  enough : 1 < Fintype.card α

namespace Layout

variable (p : Layout α) (A : Finset α) (u v : ℝ)

/-- Distance in pivot steps. -/
def distance : ℕ := p.T.card - p.S.card + 1

def left := sample A p.S p.T u (v+1)

def right := sample A p.U p.Z u v

theorem readings :
    p.left A u v = profile (density A) (Fintype.card α) p.S.card p.T.card u ∧
    p.right A u v = profile (density A) (Fintype.card α) (p.S.card+1) (p.T.card+1) u := by
  constructor
  · exact sample_eq _ _ _ _ _ p.left_nested p.enough
  · rw [right, sample_eq _ _ _ _ _ p.right_nested p.enough,
        p.first_step, p.second_step, Nat.cast_add, Nat.cast_add, Nat.cast_one]

theorem calibration :
    (p.right A u v).first - (p.left A u v).first = density A := by
  rw [(p.readings A u v).1, (p.readings A u v).2]
  dsimp [profile]
  ring

/-- The input to the estimator consists only of the two observable readings.
Either event type works when its covariance is nonzero. -/
theorem recover (P : Reading) (hp : P = p.left A u v ∨ P = p.right A u v) (hc : P.C ≠ 0) :
    estimate (p.left A u v) (p.right A u v) P = p.distance := by
  have hm : (1 : ℝ) < Fintype.card α := by exact_mod_cast p.enough
  rw [(p.readings A u v).1, (p.readings A u v).2] at hp ⊢
  rw [profile_inversion _ _ _ _ _ hm _ hp hc, distance, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (card_le_card p.left_nested), add_comm]

omit [DecidableEq α] in
theorem factor_pos (hm : 1 < Fintype.card α) (h₁ : 0 < A.card)
    (h₂ : A.card < Fintype.card α) : 0 < factor (density A) (Fintype.card α) := by
  have hm' : (1 : ℝ) < Fintype.card α := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < Fintype.card α := by linarith
  have hr : 0 < density A := by unfold density; positivity
  have hr' : density A < 1 := (div_lt_one hm0).mpr (by exact_mod_cast h₂)
  exact div_pos (mul_pos hr (sub_pos.mpr hr')) (sub_pos.mpr hm')

/-- With a nonconstant population, the only singular pair is the two end pivots. -/
theorem singular_iff (h₁ : 0 < A.card) (h₂ : A.card < Fintype.card α) :
    ((p.left A u v).C = 0 ∧ (p.right A u v).C = 0) ↔
    (p.S.card = 0 ∧ p.Z.card = Fintype.card α) := by
  rw [(p.readings A u v).1, (p.readings A u v).2, p.second_step]
  have hZ := card_le_univ p.Z
  rw [p.second_step] at hZ
  have ht : (p.T.card : ℝ) < Fintype.card α := by
    exact_mod_cast (show p.T.card < Fintype.card α by omega)
  have hx : (p.S.card : ℝ) + 1 ≠ 0 := by positivity
  have hk := ne_of_gt (factor_pos A p.enough h₁ h₂)
  simp [profile, hk, hx, sub_ne_zero.mpr (ne_of_gt ht), sub_eq_zero]
  norm_cast
  exact fun _ => eq_comm

theorem adjacent_iff (h₁ : 0 < A.card) (h₂ : A.card < Fintype.card α) :
    correction (p.left A u v) (p.right A u v) = 0 ↔ p.distance = 1 := by
  rw [(p.readings A u v).1, (p.readings A u v).2, correction_eq]
  have hk := ne_of_gt (factor_pos A p.enough h₁ h₂)
  have hst := card_le_card p.left_nested
  simp [hk, sub_eq_zero, distance]
  omega

end Layout

/-! Concrete identifiability and sharp failure examples at half filling. -/

def inner : Layout (Fin 4) where
  S := {0}
  T := {0,1,2}
  U := {0,1}
  Z := univ
  left_nested := by decide
  right_nested := by decide
  first_step := by decide
  second_step := by decide
  enough := by decide

theorem half_full (u v : ℝ) :
    let L := inner.left {0,1} u v
    let R := inner.right {0,1} u v
    0 < L.C ∧ R.C = 0 ∧ estimate L R L = 3 := by
  dsimp only
  rw [(inner.readings _ u v).1, (inner.readings _ u v).2]
  norm_num [inner, density, profile, factor, noise, estimate, correction]

private def endPairTwo : Layout (Fin 2) where
  S := ∅
  T := {0}
  U := {0}
  Z := univ
  left_nested := by decide
  right_nested := by decide
  first_step := by decide
  second_step := by decide
  enough := by decide

private def endPairFour : Layout (Fin 4) where
  S := ∅
  T := {0,1,2}
  U := {0}
  Z := univ
  left_nested := by decide
  right_nested := by decide
  first_step := by decide
  second_step := by decide
  enough := by decide

/-- No universal decoder of these two readings can cover the singular case.
Distances two and four give identical data even at the same density. -/
theorem no_total_decoder :
    ¬ ∃ D : Reading → Reading → ℕ, ∀ (m : ℕ) (p : Layout (Fin m))
      (A : Finset (Fin m)), 0 < A.card → A.card < m → ∀ u v : ℝ,
        D (p.left A u v) (p.right A u v) = p.distance := by
  rintro ⟨D,h⟩
  have h₂ := h 2 endPairTwo {0} (by decide) (by decide) 0 0
  have h₄ := h 4 endPairFour {0,1} (by decide) (by decide) 0 0
  rw [(endPairTwo.readings _ _ _).1, (endPairTwo.readings _ _ _).2] at h₂
  rw [(endPairFour.readings _ _ _).1, (endPairFour.readings _ _ _).2] at h₄
  norm_num [endPairTwo, endPairFour, density, profile, factor, noise, Layout.distance] at h₂ h₄
  omega

/-! Integrate the signed subsequence at one pivot, without observing other
swaps. Use zero-based coordinates here. Extend a finite word arbitrarily
past its right boundary and supply only legal pivots. -/
namespace History

abbrev Word := ℕ → Bool

def occ (w : Word) (i : ℕ) : ℝ := if w i then 1 else 0

def level (w : Word) (p : ℕ) : ℝ := ∑ i ∈ range (p+1), occ w i

def advance (w : Word) (k : ℕ) : Word := fun i => w (Equiv.swap k (k+1) i)

def direction (w : Word) (k : ℕ) : ℝ := occ w (k+1) - occ w k

theorem step (w : Word) (k p : ℕ) :
    level (advance w k) p = level w p + if k = p then direction w k else 0 := by
  have h (i : ℕ) : occ (advance w k) i = occ w i +
      (if i = k then direction w k else 0) - (if i = k+1 then direction w k else 0) := by
    by_cases h₁ : i = k
    · subst i
      simp [occ, advance, direction]
    by_cases h₂ : i = k+1
    · subst i
      simp [occ, advance, direction]
    simp [h₁, h₂, occ, advance, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  simp only [level, h, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_range]
  split_ifs <;> first | omega | ring

def last : Word → List ℕ → Word
  | w, [] => w
  | w, k :: ks => last (advance w k) ks

/-- A pivot sees the subsequence of its own signed swaps, in order. -/
def record (p : ℕ) : Word → List ℕ → List ℝ
  | _, [] => []
  | w, k :: ks =>
    let tail := record p (advance w k) ks
    if k = p then direction w k :: tail else tail

theorem integrated (p : ℕ) (w : Word) (ks : List ℕ) :
    (record p w ks).sum = level (last w ks) p - level w p := by
  induction ks generalizing w with
  | nil => simp [record, last]
  | cons k ks ih =>
    by_cases h : k = p <;> simp [last, record, h, ih, step]
    ring

/-- At a new successful event the direction also reveals the pre-event
occupation. Subtracting this bit gives precisely the count before the pivot,
up to a single constant shared by all readings at that cut. -/
theorem adjusted (p : ℕ) (w : Word) (ks : List ℕ)
    (hs : (last w ks) p ≠ (last w ks) (p+1)) :
    (record p w ks).sum - (1 - direction (last w ks) p) / 2 =
      (∑ i ∈ range p, occ (last w ks) i) - level w p := by
  have hbit : (1 - direction (last w ks) p) / 2 = occ (last w ks) p := by
    unfold direction occ
    cases h : (last w ks) p <;> cases h' : (last w ks) (p+1) <;> simp_all
  rw [hbit, integrated]
  unfold level
  rw [sum_range_succ]
  ring

end History

/-! Equilibrium event conditioning. A site label is arbitrary, so in the
event calculation we rename the chosen two sites to none and some none.
Weights in this section are counting measures, normalized only at the end. -/
namespace Equilibrium

abbrev State (β : Type*) := β → Bool

def total (w : State α) := ∑ i, if w i then (1 : ℕ) else 0

def onSlice (k : ℕ) (f : State α → ℝ) : ℝ :=
  ∑ w : State α, if total w = k then f w else 0

theorem invariant (k : ℕ) (τ : Equiv.Perm α) (f : State α → ℝ) :
    onSlice k (fun w => f (w ∘ τ)) = onSlice k f := by
  have ht (w : State α) : total (w ∘ τ) = total w :=
    Equiv.sum_comp τ (fun i => if w i then (1 : ℕ) else 0)
  let e : Equiv.Perm (State α) := τ.symm.arrowCongr (Equiv.refl Bool)
  have he (w : State α) : e w = w ∘ τ := rfl
  unfold onSlice
  rw [← Equiv.sum_comp e (fun w => if total w = k then f w else 0)]
  simp only [he, ht]

/-- The sum of generator contributions vanishes on the uniform k-slice
for any fixed rates on a finite family of potential exchanges. An equal
pair contributes zero because swapping it fixes the state. -/
theorem stationary {ι : Type*} [Fintype ι] (k : ℕ) (i j : ι → α) (rate : ι → ℝ)
    (f : State α → ℝ) :
    onSlice k (fun w => ∑ p, rate p * (f (w ∘ Equiv.swap (i p) (j p)) - f w)) = 0 := by
  let g (p : ι) (w : State α) := f (w ∘ Equiv.swap (i p) (j p))
  calc
    _ = ∑ p, rate p * (onSlice k (g p) - onSlice k f) := by
      unfold onSlice
      simp only [← sum_sub_distrib, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      by_cases h : total w = k <;> simp [h,g]
    _ = 0 := by simp [g, invariant]

def occupied (A : Finset α) : State α := fun i => decide (i ∈ A)

omit [DecidableEq α] in
private theorem total_card (w : State α) :
    total w = (univ.filter (fun i => w i = true)).card := by simp [total]

private theorem orbit (A : Finset α) (w : State α) (hw : total w = A.card) :
    ∃ τ : Equiv.Perm α, w = occupied A ∘ τ := by
  have hc : Fintype.card {x // w x = true} = Fintype.card {x // x ∈ A} := by
    simpa [Fintype.card_subtype, total_card] using hw
  let e := Fintype.equivOfCardEq hc
  refine ⟨e.extendSubtype, ?_⟩
  funext i
  cases h : w i with
  | true => simp [occupied, e.extendSubtype_mem i h]
  | false => simp [occupied, e.extendSubtype_not_mem i (by simp [h])]

private theorem orbit_avg (A : Finset α) (w : State α) (hw : total w = A.card)
    (f : State α → ℝ) :
    avg (fun σ => f (w ∘ σ)) = avg (fun σ => f (occupied A ∘ σ)) := by
  obtain ⟨τ, rfl⟩ := orbit A w hw
  unfold avg
  exact congrArg (fun x : ℝ => x / Fintype.card (Equiv.Perm α))
    (Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => f (occupied A ∘ σ)))

theorem slice_eq (A : Finset α) (f : State α → ℝ) :
    onSlice A.card f =
      onSlice A.card (fun _ : State α => 1) * avg (fun σ => f (occupied A ∘ σ)) := by
  calc
    _ = avg (fun σ : Equiv.Perm α => onSlice A.card (fun w => f (w ∘ σ))) := by
      simp_rw [invariant, avg_const]
    _ = _ := by
      unfold onSlice
      rw [← avg_sum univ (fun (w : State α) (σ : Equiv.Perm α) => if total w = A.card then f (w ∘ σ) else 0), sum_mul]
      apply sum_congr rfl
      intro w _
      by_cases hw : total w = A.card
      · simp only [hw, ite_true, one_mul]
        exact orbit_avg A w hw f
      · simp [hw, avg_const]

private theorem slice_positive (A : Finset α) :
    0 < onSlice A.card (fun _ : State α => 1) := by
  have he : total (occupied A) = A.card := by simp [total_card, occupied]
  apply sum_pos'
  · intro w _
    split <;> norm_num
  · exact ⟨occupied A, mem_univ _, by simp [he]⟩

abbrev Full (β : Type*) := State (Option (Option β))

/-- Unnormalized successful-event intensity of f at one chosen pair.
The total number of occupied sites is k+1 before the swap. -/
def flux (k : ℕ) (q : ℝ) (f : State α → ℝ) :=
  onSlice (k+1) (fun w : Full α =>
    if w none = w (some none) then 0 else q * f (fun i => w (some (some i))))

/-- Reindex over the two possible orders of 01 and the remaining bits.
Only a fixed rate q on the chosen pair enters this count. -/
theorem flux_eq (k : ℕ) (q : ℝ) (f : State α → ℝ) :
    flux k q f = 2 * q * onSlice k f := by
  let e : Bool × Bool × State α ≃ Full α :=
    { toFun := fun p i => match i with
        | none => p.1
        | some none => p.2.1
        | some (some j) => p.2.2 j
      invFun := fun w => (w none, w (some none), fun j => w (some (some j)))
      left_inv := fun _ => rfl
      right_inv := by
        intro w
        funext i
        rcases i with _ | (_ | i) <;> rfl }
  have ht (a b : Bool) (w : State α) :
      total (e (a,b,w)) = (if a then 1 else 0) + ((if b then 1 else 0) + total w) := by
    unfold total
    rw [Fintype.sum_option, Fintype.sum_option]
    rfl
  unfold flux onSlice
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ht]
  simp only [e, Equiv.coe_fn_mk, ite_true, Bool.false_eq_true, ite_false, zero_add,
    Bool.true_eq_false, ite_self, sum_const_zero, add_zero]
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro w _
  by_cases hw : total w = k <;> simp [Nat.add_comm 1, hw]
  ring

/-- Normalize the rate-weighted sum by all accepted events at the chosen pivot. -/
def eventAvg (k : ℕ) (q : ℝ) (f : State α → ℝ) :=
  flux k q f / flux k q (fun _ : State α => 1)

/-- Conditioning the uniform equilibrium on a successful event gives the
permutation ensemble for every observable of the unpinned bits. -/
theorem event_law (A : Finset α) {q : ℝ} (hq : 0 < q) (f : State α → ℝ) :
    eventAvg A.card q f = avg (fun σ => f (occupied A ∘ σ)) := by
  have hp := slice_positive A
  rw [eventAvg, flux_eq, flux_eq, slice_eq A f]
  field_simp

def readLevel (S : Finset α) (u : ℝ) (w : State α) : ℝ :=
  (∑ i ∈ S, if w i then (1 : ℝ) else 0) + u

def eventReading (k : ℕ) (q : ℝ) (S T : Finset α) (u v : ℝ) : Reading :=
  let f := readLevel S u
  let g := readLevel T v
  let E := eventAvg (α := α) k q
  let C := fun (X Y : State α → ℝ) => E (fun w => X w * Y w) - E X * E Y
  ⟨E f, C f f, C g g, C f g⟩

theorem event_reading (A S T : Finset α) {q : ℝ} (hq : 0 < q) (u v : ℝ) :
    eventReading A.card q S T u v = sample A S T u v := by
  simp only [eventReading, event_law A hq, readLevel, occupied, Function.comp_apply,
    decide_eq_true_eq, sample, observe, cov, count, bit]

/-- Two different positive pivot rates are allowed. The only data supplied
to the decoder are observed readings. The side with nonsingular covariance
may be chosen after observing both readings. -/
theorem distance_from_events (p : Layout α) (A : Finset α) {q₁ q₂ : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (u v : ℝ) :
    let L := eventReading A.card q₁ p.S p.T u (v+1)
    let R := eventReading A.card q₂ p.U p.Z u v
    ∀ P : Reading, (P = L ∨ P = R) → P.C ≠ 0 → estimate L R P = p.distance := by
  dsimp only
  rw [event_reading A _ _ hq₁, event_reading A _ _ hq₂]
  exact p.recover A u v


/-- Use whichever covariance is available, without knowing size or density. -/
def decode (L R : Reading) : ℝ := by
  classical
  exact estimate L R (if L.C = 0 then R else L)

theorem decode_events (p : Layout α) (A : Finset α) (h₁ : 0 < A.card)
    (h₂ : A.card < Fintype.card α) (hne : ¬ (p.S.card = 0 ∧ p.Z.card = Fintype.card α))
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (u v : ℝ) :
    decode (eventReading A.card q₁ p.S p.T u (v+1)) (eventReading A.card q₂ p.U p.Z u v) =
      p.distance := by
  have h := mt (p.singular_iff A u v h₁ h₂).mp hne
  rw [event_reading A _ _ hq₁, event_reading A _ _ hq₂]
  change decode (p.left A u v) (p.right A u v) = _
  unfold decode
  split
  · exact p.recover A u v _ (.inr rfl) (fun hr => h ⟨by assumption, hr⟩)
  · exact p.recover A u v _ (.inl rfl) (by assumption)

def initial (m i : ℕ) : Finset (Fin m) := univ.filter (fun t => t.val < i)

theorem size_initial {m i : ℕ} (hi : i ≤ m) : (initial m i).card = i := by
  have he : initial m i = univ.map (Fin.castLEEmb hi) := by
    ext t
    simp only [initial, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · exact fun h => ⟨⟨t.val,h⟩, rfl⟩
    · rintro ⟨x,rfl⟩
      exact x.isLt
  rw [he, card_map, card_fin]

private theorem nested_initial {m i j : ℕ} (h : i ≤ j) : initial m i ⊆ initial m j := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hx).2 h⟩

/-- Zero-based pivots i and j on m+2 sites with k+1 occupied. Remove
the two sites of the selected event and retain the other sites in order.
This is an exact identity of conditional equilibrium statistics. -/
theorem line_distance {m i j k : ℕ} (hij : i < j) (hj : j ≤ m)
    (hk : 0 < k) (hkm : k < m) (hends : ¬ (i = 0 ∧ j = m))
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (u v : ℝ) :
    decode (eventReading k q₁ (initial m i) (initial m (j-1)) u (v+1))
           (eventReading k q₂ (initial m (i+1)) (initial m j) u v) =
      ((j-i : ℕ) : ℝ) := by
  have h₁ := size_initial (show i ≤ m by omega)
  have h₂ := size_initial (show j-1 ≤ m by omega)
  have h₃ := size_initial (show i+1 ≤ m by omega)
  have h₄ := size_initial hj
  have hK := size_initial hkm.le
  let p : Layout (Fin m) :=
    { S := initial m i
      T := initial m (j-1)
      U := initial m (i+1)
      Z := initial m j
      left_nested := nested_initial (by omega)
      right_nested := nested_initial (by omega)
      first_step := by rw [h₃, h₁]
      second_step := by rw [h₄, h₂]; omega
      enough := by rw [Fintype.card_fin]; omega }
  have hdist : p.distance = j-i := by
    dsimp [p,Layout.distance]
    rw [h₁, h₂]
    omega
  have h := decode_events p (initial m k) (by omega)
    (by rw [hK, Fintype.card_fin]; exact hkm)
    (by simpa only [p, h₁, h₄, Fintype.card_fin] using hends) hq₁ hq₂ u v
  rw [hdist, hK] at h
  exact h

end Equilibrium
end TwoCuts
