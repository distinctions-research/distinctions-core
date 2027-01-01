module

public import Distinctions.Arrow.Examples
public import Distinctions.Core.FiniteProbInfo

@[expose] public section

/-!
# From edge invariance to zero path cost

Which_Reversal.md, §3, equation (3). Under the uniform stationary law,
the per-step divergence is KL on ordered edges. This connects the exact
integer computation to a statement about real logarithms.
-/

noncomputable section

namespace Distinctions.Arrow

open Distinctions.FiniteProbInfo

/-- A positive transition table with a common denominator. Equal column
sums certify stationarity of the uniform distribution. -/
structure Chain where
  weight : State → State → ℕ
  scale : ℕ
  scale_pos : 0 < scale
  positive : ∀ x y, 0 < weight x y
  rows : ∀ x, ∑ y, weight x y = scale
  cols : ∀ y, ∑ x, weight x y = scale

def symmetricChain : Chain where
  weight := symmetric
  scale := 16
  scale_pos := by decide
  positive := by decide +kernel
  rows := by decide +kernel
  cols := by decide +kernel

def asymmetricChain : Chain where
  weight := asymmetric
  scale := 20
  scale_pos := by decide
  positive := by decide +kernel
  rows := by decide +kernel
  cols := by decide +kernel

namespace Chain

variable (T : Chain)

private theorem denom_pos : 0 < 8 * (T.scale : ℝ) :=
  mul_pos (by norm_num) (by exact_mod_cast T.scale_pos)

/-- Uniform stationary weight 1/8 times the transition probability. -/
def edges : Law (State × State) where
  mass p := (T.weight p.1 p.2 : ℝ) / (8 * T.scale)
  nonneg p := div_nonneg (Nat.cast_nonneg _) T.denom_pos.le
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
    rw [Fintype.sum_prod_type]
    simp only [T.rows, Finset.sum_const, Finset.card_univ, State,
      Fintype.card_fin, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_inv_cancel₀ T.denom_pos.ne'

def reverseEdges (f : State → State) (hf : Function.Involutive f) :
    State × State ≃ State × State where
  toFun p := (f p.2, f p.1)
  invFun p := (f p.2, f p.1)
  left_inv p := by simp [hf p.1, hf p.2]
  right_inv p := by simp [hf p.1, hf p.2]

variable {f : State → State} (hf : Function.Involutive f)

def reversed : Law (State × State) where
  mass p := T.edges.mass (reverseEdges f hf p)
  nonneg _ := T.edges.nonneg _
  total := ((reverseEdges f hf).sum_comp T.edges.mass).trans T.edges.total

theorem supported : T.edges.Supported (T.reversed hf) := by
  intro p _
  exact div_pos (Nat.cast_pos.mpr (T.positive (f p.2) (f p.1))) T.denom_pos

/-- Path divergence per update in nats. -/
def cost : ℝ := T.edges.kl (T.reversed hf) (T.supported hf)

/-- Transition probabilities K of the three-bit process. -/
def transition (x y : State) : ℝ := (T.weight x y : ℝ) / T.scale

theorem transition_rows (x : State) : ∑ y, T.transition x y = 1 := by
  simp only [transition, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, T.rows]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr T.scale_pos.ne')

theorem transition_cols (y : State) : ∑ x, T.transition x y = 1 := by
  simp only [transition, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, T.cols]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr T.scale_pos.ne')

theorem edges_mass (x y : State) :
    T.edges.mass (x, y) = 1 / 8 * T.transition x y := by
  simp only [edges, transition, div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

/-- Equation (3) in terms of transition probabilities. -/
theorem cost_formula : T.cost hf =
    1 / 8 * ∑ x, ∑ y, T.transition x y *
      Real.log (T.transition x y / T.transition (f y) (f x)) := by
  rw [cost, Law.kl, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change T.edges.mass (x, y) * Real.log (T.edges.mass (x, y) / T.edges.mass (f y, f x)) = _
  rw [T.edges_mass, T.edges_mass, mul_div_mul_left _ _ (by norm_num : (1 : ℝ) / 8 ≠ 0), mul_assoc]

theorem cost_eq_zero_iff :
    T.cost hf = 0 ↔ ∀ x y, T.weight x y = T.weight (f y) (f x) := by
  rw [cost, Law.kl_eq_zero_iff]
  constructor
  · intro he x y
    have h := congrArg (fun P : Law (State × State) => P.mass (x, y)) he
    change (T.weight x y : ℝ) / (8 * T.scale) =
      (T.weight (f y) (f x) : ℝ) / (8 * T.scale) at h
    exact Nat.cast_injective (div_left_inj' T.denom_pos.ne' |>.mp h)
  · intro he
    ext p
    simp only [edges, reversed, reverseEdges, Equiv.coe_fn_mk]
    rw [he p.1 p.2]

theorem mem_survivors_cost :
    f ∈ survivors T.weight ↔ ∃ hi : Function.Involutive f, T.cost hi = 0 := by
  rw [mem_survivors_iff]
  constructor
  · exact fun ⟨hi, he⟩ => ⟨hi, (T.cost_eq_zero_iff hi).mpr he⟩
  · exact fun ⟨hi, he⟩ => ⟨hi, (T.cost_eq_zero_iff hi).mp he⟩

end Chain

theorem symmetric_zero_iff {f : State → State} (hf : Function.Involutive f) :
    symmetricChain.cost hf = 0 ↔ f = reflect ∨ f = flipReflect := by
  rw [← mem_symmetric_iff, symmetricChain.cost_eq_zero_iff hf, mem_survivors_iff]
  exact (and_iff_right hf).symm

theorem asymmetric_cost_pos {f : State → State} (hf : Function.Involutive f) :
    0 < asymmetricChain.cost hf := by
  have hn : asymmetricChain.cost hf ≠ 0 :=
    fun h => not_mem_asymmetric f (asymmetricChain.mem_survivors_cost.mpr ⟨hf, h⟩)
  exact lt_of_le_of_ne (Law.kl_nonneg _ _ (asymmetricChain.supported hf)) hn.symm

private theorem cardinality (l : List (State → State)) (hl : l.Nodup)
    (P : (State → State) → Prop) (he : ∀ f, f ∈ l ↔ P f) :
    Nat.card {f // P f} = l.length := by
  classical
  have e : {f // P f} ≃ {f // f ∈ l.toFinset} :=
    Equiv.subtypeEquivRight fun f => (he f).symm.trans List.mem_toFinset.symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup hl]

theorem total_involutions :
    Nat.card {f : State → State // Function.Involutive f} = 764 :=
  (cardinality candidates candidates_nodup _ mem_candidates_iff).trans count

/-- Exact counts among all involutions, with zero tested by actual KL. -/
theorem zero_cost_counts :
    Nat.card {f : State → State // ∃ hf : Function.Involutive f, symmetricChain.cost hf = 0} = 2 ∧
    Nat.card {f : State → State // ∃ hf : Function.Involutive f, asymmetricChain.cost hf = 0} = 0 :=
  ⟨(cardinality _ (survivors_nodup symmetric) _
      (fun _ => symmetricChain.mem_survivors_cost)).trans symmetric_count,
   (cardinality _ (survivors_nodup asymmetric) _
      (fun _ => asymmetricChain.mem_survivors_cost)).trans asymmetric_count⟩

end Distinctions.Arrow
