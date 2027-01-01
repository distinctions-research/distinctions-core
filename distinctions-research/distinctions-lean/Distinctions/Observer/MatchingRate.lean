module

public import Distinctions.Observer.Pairing
public import Distinctions.Observer.MatchingSpan
public import Distinctions.Observer.FrameBudget
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Hamming covers, purity and the growth rate of the Bell span

All dimensions refer to the real amplitude matrices of the given Bell strings.
The asymptotic theorem uses no independence, no sampling model and no fixed
ordering of the sites. Its covering condition allows the centers to depend
on the requested radius.
-/

noncomputable section
namespace Distinctions.Observer.MatchingRate

open Finset Module Equiv Filter Pairing MatchingSpan
open scoped RealInnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I]
variable (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]

/-- Size of the smallest subspace containing the entire list of amplitudes. -/
def width (F : Finset (Perm I)) : ℕ :=
  finrank ℝ (Submodule.span ℝ ((bell (D := D)) '' (F : Set (Perm I))))

theorem width_le (F C : Finset (Perm I)) (r : ℕ)
    (hc : ∀ π ∈ F, ∃ σ ∈ C, distance π σ ≤ r) :
    width D F ≤ C.card * volume (Fintype.card I) (Fintype.card D ^ 2 - 1) r := by
  exact span_bound (Classical.arbitrary D) F C r hc
    (fun _ => 1 / Real.sqrt ((Fintype.card D : ℝ)^Fintype.card I))

/-- Even a subfamily must pay at least one unit of purity times dimension. -/
theorem width_purity (F T : Finset (Perm I)) (ht : T ⊆ F) (hne : T.Nonempty) :
    1 ≤ (width D F : ℝ) * purity D T := by
  let e : Amp I D ≃ₗ[ℝ] EuclideanSpace ℝ (Registers I D) :=
    (LinearEquiv.curry ℝ ℝ (I → D) (I → D)).symm.trans (WithLp.linearEquiv 2 ℝ _).symm
  let v (π : Perm I) := e (bell π)
  let p := Submodule.span ℝ ((bell (D := D)) '' (F : Set (Perm I)))
  have hv (π σ : Perm I) : ⟪v π,v σ⟫ = overlap D π σ := by
    rw [overlap_registers, PiLp.inner_apply]
    apply sum_congr rfl
    intro u _
    rw [real_inner_comm]
    rfl
  have key := FrameBudget.in_subspace T v (fun i _ => (hv i i).trans (overlap_self D i))
    (p.map e.toLinearMap) (fun π hπ =>
      ⟨bell π, Submodule.subset_span ⟨π, ht hπ, rfl⟩, rfl⟩)
  rw [e.finrank_map_eq] at key
  simp_rw [hv] at key
  have hm : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  rw [purity_eq, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  exact key

/-- A small bound B on the reciprocal purities buys at most 2B centers. -/
theorem sparse_cover (F : Finset (Perm I)) (r : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : 2 * B ≤ (Fintype.card D : ℝ) ^ (r+1))
    (hp : ∀ T ⊆ F, T.Nonempty → 1 ≤ B * purity D T) :
    ∃ T ⊆ F, (T.card : ℝ) ≤ 2 * B ∧
      ∀ π ∈ F, ∃ σ ∈ T, distance π σ ≤ r := by
  obtain ⟨T,ht,hs,hc⟩ := separated_cover F r
  refine ⟨T,ht,?_,hc⟩
  rcases T.eq_empty_or_nonempty with h0 | hn
  · simp [h0, hB]
  have hm : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hd : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he := (hp T ht hn).trans
    (mul_le_mul_of_nonneg_left (purity_le D hn hs) hB)
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, mul_one] at he
  have hsmall : B / (Fintype.card D : ℝ) ^ (r+1) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have : 1 / 2 ≤ B / T.card := by linarith
  rw [div_le_div_iff₀ (by norm_num) hm] at this
  linarith

/-- Evaluate the binomial series at a small positive argument. -/
theorem volume_weighted (n q r : ℕ) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    (volume n q r : ℝ) * t^r ≤ Real.exp (n * ((q : ℝ) * t)) := by
  calc
    _ ≤ ((q : ℝ) * t + 1) ^ n := by
      rw [volume, Nat.cast_sum, sum_mul, add_pow]
      apply sum_le_sum
      intro k _
      split
      · rename_i hk
        rw [Nat.cast_mul, Nat.cast_pow, one_pow, mul_one, mul_pow]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le hu hk)
          (by positivity : 0 ≤ (n.choose k : ℝ) * (q : ℝ)^k)).trans_eq (by ring)
      · rw [Nat.cast_zero, zero_mul]
        positivity
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n


/-- The radius is uniform in the string length. -/
theorem small_volume (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n r : ℕ, (r : ℝ) ≤ δ * n →
      (volume n q r : ℝ) ≤ Real.exp (ε * n) := by
  let t := min 1 ((ε/2) / ((q:ℝ) + 1))
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := min_le_left _ _
  have hq : (q:ℝ) * t ≤ ε/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < (q:ℝ)+1)).mp
      (min_le_right (1:ℝ) ((ε/2) / ((q:ℝ) + 1)))
    change t * ((q:ℝ)+1) ≤ _ at h
    nlinarith
  have hl := Real.log_nonpos ht.le hu
  let δ := (ε/2) / (1 - Real.log t)
  have hp : 0 < 1 - Real.log t := by linarith
  refine ⟨δ, by unfold δ; positivity, ?_⟩
  intro n r hr
  have hd : δ * (1 - Real.log t) = ε/2 := div_mul_cancel₀ _ hp.ne'
  have h1 := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg n : (0:ℝ) ≤ _)
  have h2 := mul_le_mul_of_nonneg_right hr hp.le
  have h3 := congrArg (fun x : ℝ => x * n) hd
  apply le_of_mul_le_mul_right _ (pow_pos ht r)
  apply (volume_weighted n q r ht hu).trans
  rw [show t^r = Real.exp (r * Real.log t) by rw [Real.exp_nat_mul, Real.exp_log ht],
    ← Real.exp_add, Real.exp_le_exp]
  dsimp at h3
  linarith [Nat.cast_nonneg (α := ℝ) r]


abbrev Family := ∀ n : ℕ, Finset (Perm (Fin n))

/-- The quantifiers also cover families that are empty at some lengths. -/
def SmallSpan (F : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (width D (F n) : ℝ) ≤ Real.exp (ε * n)

def SmallCovers (F : Family) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∃ C ⊆ F n, (C.card : ℝ) ≤ Real.exp (ε * n) ∧
      ∀ π ∈ F n, ∃ σ ∈ C, distance π σ ≤ ⌊δ * n⌋₊

/-- It suffices to test uniform distributions on all nonempty subfamilies. -/
def SmallCollision (F : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ T ⊆ F n, T.Nonempty → 1 ≤ Real.exp (ε * n) * purity D T

theorem span_of_covers {F : Family} (h : SmallCovers F) : SmallSpan D F := by
  intro ε he
  obtain ⟨δ,hd,hv⟩ := small_volume (Fintype.card D ^ 2 - 1) (half_pos he)
  filter_upwards [h δ hd _ (half_pos he)] with n hn
  obtain ⟨C,_,hs,hc⟩ := hn
  have hb := width_le D (F n) C _ hc
  rw [Fintype.card_fin] at hb
  have h' := Nat.cast_le (α := ℝ) |>.mpr hb
  rw [Nat.cast_mul] at h'
  apply h'.trans
  have hg := hv n _ (Nat.floor_le (by positivity : 0 ≤ δ * n))
  apply (mul_le_mul hs hg (by positivity) (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

theorem collision_of_span {F : Family} (h : SmallSpan D F) : SmallCollision D F := by
  intro ε he
  filter_upwards [h ε he] with n hn
  intro T ht hne
  have hp : 0 ≤ purity D T := by
    rw [purity_eq]
    positivity
  exact (width_purity D _ _ ht hne).trans (mul_le_mul_of_nonneg_right hn hp)

private theorem absorb {u v : ℝ} (h : u < v) :
    ∀ᶠ n : ℕ in atTop, 2 * Real.exp (u * n) ≤ Real.exp (v * n) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / (v-u))
  filter_upwards [eventually_ge_atTop m] with n hn
  have h1 := (div_lt_iff₀ (sub_pos.mpr h)).mp
    (hm.trans_le (Nat.cast_le.mpr hn))
  have h2 : 2 ≤ Real.exp (v * n - u * n) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  rwa [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h2

theorem covers_of_collision (hd : 2 ≤ Fintype.card D) {F : Family}
    (h : SmallCollision D F) : SmallCovers F := by
  intro δ hδ ε hε
  have hlog := Real.log_pos (show 1 < (Fintype.card D : ℝ) by exact_mod_cast hd)
  let u := min ε (δ * Real.log (Fintype.card D)) / 2
  have hu : 0 < u := by unfold u; positivity
  have h1 : u < ε := lt_of_lt_of_le (half_lt_self (by positivity)) (min_le_left _ _)
  have h2 : u < δ * Real.log (Fintype.card D) :=
    lt_of_lt_of_le (half_lt_self (by positivity)) (min_le_right _ _)
  filter_upwards [h u hu, absorb h1, absorb h2] with n hn hε' hδ'
  have hr : δ * n < ((⌊δ * n⌋₊ + 1 : ℕ) : ℝ) := by
    simpa using Nat.lt_floor_add_one (δ * n)
  have ha : 2 * Real.exp (u * n) ≤ (Fintype.card D : ℝ) ^ (⌊δ * n⌋₊+1) := by
    apply hδ'.trans
    rw [show (Fintype.card D : ℝ) ^ (⌊δ * n⌋₊+1) =
         Real.exp (((⌊δ * n⌋₊+1:ℕ):ℝ) * Real.log (Fintype.card D)) by
            rw [Real.exp_nat_mul, Real.exp_log (by positivity : (0:ℝ)<Fintype.card D)],
        Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hr.le hlog.le]
  obtain ⟨T, ht, hm, hc⟩ := sparse_cover D (F n) _ (Real.exp_pos _).le ha hn
  exact ⟨T,ht,hm.trans hε',hc⟩

theorem cover_iff_span (hd : 2 ≤ Fintype.card D) (F : Family) :
    SmallCovers F ↔ SmallSpan D F :=
  ⟨span_of_covers D, fun h => covers_of_collision D hd (collision_of_span D h)⟩
end Distinctions.Observer.MatchingRate
