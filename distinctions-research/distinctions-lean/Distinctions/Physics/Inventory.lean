module

public import Distinctions.Core.FiniteGroupAvg

@[expose] public section

/-!
# Quantitative finite inventory contraction

Instead of maximizing on a compact unit sphere we use an explicit loss from
two orderings in a single inventory. All probabilities are finite real weights.
-/

noncomputable section
namespace Distinctions.FiniteGroupAvg
open Finset FiniteProbInfo
open scoped RealInnerProductSpace

variable {Ω Γ E : Type} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The fiber sum identity is meaningful even on null fibers. -/
def Conditional (P : Law Ω) (obs : Ω → Γ) (X : Ω → E) (Y : Γ → E) : Prop :=
  ∀ j, ∑ i ∈ univ.filter (fun i => obs i = j), P.mass i • (X i - Y j) = 0

variable {P : Law Ω} {obs : Ω → Γ} {X : Ω → E} {Y : Γ → E}

theorem Conditional.pythagoras (h : Conditional P obs X Y) :
    P.mean (fun i => ‖X i - Y (obs i)‖^2) + P.mean (fun i => ‖Y (obs i)‖^2) =
    P.mean (fun i => ‖X i‖^2) := by
  have ho : ∑ i, P.mass i * ⟪X i - Y (obs i), Y (obs i)⟫ = 0 := by
    rw [← sum_fiberwise univ obs]
    refine sum_eq_zero fun j _ => ?_
    have hz := congrArg (fun x => ⟪x, Y j⟫) (h j)
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at hz
    refine Eq.trans (sum_congr rfl fun i hi => ?_) hz
    rw [(mem_filter.mp hi).2]
  unfold Law.mean
  rw [← sum_add_distrib, ← add_zero (∑ i, P.mass i * ‖X i‖ ^ 2), ← mul_zero (-2:ℝ),
    ← ho, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
  ring

theorem Conditional.jensen (h : Conditional P obs X Y) :
    P.mean (fun i => ‖Y (obs i)‖^2) ≤ P.mean (fun i => ‖X i‖^2) := by
  rw [← h.pythagoras]
  exact le_add_of_nonneg_left (P.mean_nonneg _ fun _ => sq_nonneg _)

/-- At least one group element moves a zero-average vector by its norm. -/
theorem large_move {G : Type} [Group G] (R : G →* Module.End ℝ E)
    (K : Subgroup G) [Fintype K] {v : E} (h : average R K v = 0) :
    ∃ k : K, ‖v‖ ≤ ‖v - R k.val v‖ := by
  have hs : ∑ k : K, R k.val v = 0 := by
    rw [apply_average] at h
    exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))
  by_contra! hn
  have hl := (norm_sum_le univ (fun k : K => v - R k.val v)).trans_lt
    (sum_lt_sum_of_nonempty univ_nonempty fun k _ => hn k)
  rw [sum_sub_distrib, hs, sub_zero, sum_const, sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast, nsmul_eq_mul] at hl
  exact (lt_irrefl _ hl)

omit [InnerProductSpace ℝ E] in
private theorem residual_bound {δ : ℝ} (hm : ∀ i, δ ≤ P.mass i)
    (hd : 0 ≤ δ) (i : Ω) (Z : Ω → E) :
    δ * ‖Z i‖^2 ≤ P.mean (fun j => ‖Z j‖^2) := by
  refine (mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)).trans ?_
  exact single_le_sum (f := fun j => P.mass j * ‖Z j‖^2)
    (fun j _ => mul_nonneg (hd.trans (hm j)) (sq_nonneg _)) (mem_univ i)

/-- Any two outcomes in the same fiber force a loss in the conditional
second moment. A lower mass bound δ is enough, including for unequal weights. -/
theorem Conditional.loss (h : Conditional P obs X Y) {δ : ℝ}
    (hm : ∀ i, δ ≤ P.mass i) (hd : 0 ≤ δ) (i j : Ω) (hij : obs i = obs j) :
    δ * ‖X i - X j‖^2 / 4 + P.mean (fun l => ‖Y (obs l)‖^2) ≤
      P.mean (fun l => ‖X l‖^2) := by
  let Z (l : Ω) := X l - Y (obs l)
  have ht : ‖X i - X j‖ ≤ ‖Z i‖ + ‖Z j‖ := by
    have hsub : X i - X j = Z i - Z j := by simp [Z, hij]
    rw [hsub]
    exact norm_sub_le _ _
  have hh : ‖X i - X j‖^2 ≤ 2 * ‖Z i‖^2 + 2 * ‖Z j‖^2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖Z i‖ - ‖Z j‖)]
  rw [← h.pythagoras]
  refine add_le_add ?_ le_rfl
  change δ * ‖X i - X j‖^2 / 4 ≤ P.mean (fun l => ‖Z l‖^2)
  linarith only [mul_le_mul_of_nonneg_left hh hd, residual_bound hm hd i Z, residual_bound hm hd j Z]

section Block
variable {G : Type} [Group G] [Fintype (commutator G)] {R : G →* Module.End ℝ E}
  {g : Ω → G} {M : Γ → Module.End ℝ E}

/-- A block is observed through an inventory. The conditional operator
identity is required for each input vector. -/
structure Block (R : G →* Module.End ℝ E) (P : Law Ω) (obs : Ω → Γ)
    (g : Ω → G) (M : Γ → Module.End ℝ E) : Prop where
  full : ∀ i, 0 < P.mass i
  iso : ∀ a v, ‖R a v‖ = ‖v‖
  conditional : ∀ v, Conditional P obs (fun i => R (g i) v) (fun j => M j v)
  witness : ∀ k : commutator G, ∃ i j, obs i = obs j ∧ g i = g j * k.val

variable (H : Block R P obs g M)

include H in
omit [Fintype Γ] in
theorem Block.preserves {v : E} (hv : average R (commutator G) v = 0) (i : Ω) :
    average R (commutator G) (M (obs i) v) = 0 := by
  let s := univ.filter fun j => obs j = obs i
  have hpos : 0 < ∑ j ∈ s, P.mass j :=
    sum_pos' (fun j _ => P.nonneg j) ⟨i, by simp [s], H.full i⟩
  have e := congrArg (average R (commutator G)) (H.conditional v (obs i))
  simp only [map_sum, map_smul, map_sub, ← commutes, hv, map_zero,
    zero_sub, ← sum_smul] at e
  exact neg_eq_zero.mp ((smul_eq_zero.mp e).resolve_left hpos.ne')

include H in
theorem Block.contract {δ : ℝ} (hm : ∀ i, δ ≤ P.mass i) (hd : 0 ≤ δ)
    {v : E} (hv : average R (commutator G) v = 0) :
    P.mean (fun i => ‖M (obs i) v‖^2) ≤ (1 - δ/4) * ‖v‖^2 := by
  obtain ⟨k, hk⟩ := large_move R _ hv
  obtain ⟨i, j, hij, he⟩ := H.witness k
  have hl := (H.conditional v).loss hm hd i j hij
  have heq : ‖R (g i) v - R (g j) v‖ = ‖v - R k.val v‖ := by
    rw [he, map_mul, Module.End.mul_apply, ← map_sub, H.iso, norm_sub_rev]
  simp only [heq, H.iso, Law.mean_const] at hl
  linarith only [hl, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk 2) hd]

/-- A fresh independent block at each recursive call. -/
def expected (P : Law Ω) (obs : Ω → Γ) (M : Γ → Module.End ℝ E) : ℕ → E → ℝ
  | 0, v => ‖v‖^2
  | n+1, v => P.mean fun i => expected P obs M n (M (obs i) v)

include H in
theorem Block.rate [Nonempty Ω] :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ ∀ n v, average R (commutator G) v = 0 →
      expected P obs M n v ≤ α^n * ‖v‖^2 := by
  obtain ⟨i, hi, hm⟩ := exists_min_image univ P.mass univ_nonempty
  have he := single_le_sum (f := P.mass) (fun j _ => P.nonneg j) hi
  rw [P.total] at he
  let α := 1 - P.mass i / 4
  have ha : 0 ≤ α := by unfold α; linarith
  refine ⟨α, ha, by unfold α; linarith [H.full i], ?_⟩
  intro n
  induction n with
  | zero => intro v _; simp [expected]
  | succ n ih =>
    intro v hv
    rw [expected]
    calc
      _ ≤ P.mean (fun j => α^n * ‖M (obs j) v‖^2) := by
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _ (H.preserves hv j)) (P.nonneg j)
      _ ≤ α^n * (α * ‖v‖^2) := by
        rw [P.mean_scale]
        exact mul_le_mul_of_nonneg_left (H.contract (fun j => hm j (mem_univ _))
          (P.nonneg i) hv) (pow_nonneg ha _)
      _ = _ := by rw [pow_succ α n, mul_assoc]

end Block
end Distinctions.FiniteGroupAvg
