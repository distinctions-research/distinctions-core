module

public import Distinctions.Core.FiniteProbInfo

@[expose] public section

/-!
# Central placement (Autonomy, p. 9)

A token is a boundary between levels, including the two exterior boundaries.
Its position is the number of split levels to its left. Every position from
0 to d occurs. Each pair in increasing order gives one interval. Equal
positions contribute only its baseline weight 1.

We prove the extremum by summing over cuts. On the movable tokens the
number of pairs separated by *each* cut is at most floor(n²/4). Balanced
endpoints attain all these bounds at once.
-/

noncomputable section
namespace Distinctions.Autonomy.Placement
open Finset

variable {ι : Type} [Fintype ι] {κ : ℝ} {d a b : ℕ}

def bonus (κ : ℝ) (n : ℕ) := κ^n - 1

@[simp] theorem bonus_zero (κ : ℝ) : bonus κ 0 = 0 := by simp [bonus]

def excess (κ : ℝ) (p : ι → ℕ) : ℝ := ∑ i, ∑ j, bonus κ (p j - p i)

/-- The gap formula for W with B+1 boundary tokens. Natural subtraction
counts the bonus only in the direction from lower to higher position. -/
def W (κ : ℝ) (p : ι → ℕ) : ℝ :=
  (Fintype.card ι : ℝ) * (Fintype.card ι - 1 : ℝ) / 2 + excess κ p

private theorem balanced_product {x y : ℕ} (hxy : x + y = a + b)
    (hab : a ≤ b) (hba : b ≤ a+1) : x * y ≤ a * b := by
  have aux (u v : ℕ) (hs : u + v = a + b) (hu : u ≤ a) : u * v ≤ a * b := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hu
    have hv : v = k + b := by omega
    rw [hk, hv]
    nlinarith [Nat.mul_le_mul_left k (hu.trans hab)]
  rcases le_or_gt x a with h | h
  · exact aux x y hxy h
  · rw [mul_comm x y]
    exact aux y x (by omega) (by omega)

private theorem pair_cut (hk : 1 ≤ κ) (x y : ℕ) (hy : y ≤ d) :
    bonus κ (y-x) ≤ ∑ c ∈ range d,
      (if x ≤ c then (1:ℝ) else 0) * (if c < y then (1:ℝ) else 0) *
        (bonus κ (c+1) - bonus κ c) := by
  have hf : (range d).filter (fun c => x ≤ c ∧ c < y) = Ico x y := by
    ext c
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  simp only [ite_mul, one_mul, zero_mul, ← ite_and]
  rw [← sum_filter, hf]
  rcases le_total x y with h | h
  · rw [sum_Ico_sub _ h]
    have hprod := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hk (n := x)))
      (sub_nonneg.mpr (one_le_pow₀ hk (n := y-x)))
    have hp : κ^x * κ^(y-x) = κ^y := by rw [← pow_add, Nat.add_sub_of_le h]
    unfold bonus
    linarith
  · simp [Nat.sub_eq_zero_of_le h, Ico_eq_empty_of_le h]

private theorem cut_bound (p : ι → ℕ) (hc : Fintype.card ι = a + b)
    (hab : a ≤ b) (hba : b ≤ a+1) (c : ℕ) :
    (∑ i, if p i ≤ c then (1:ℝ) else 0) * (∑ j, if c < p j then (1:ℝ) else 0) ≤
      (a : ℝ) * b := by
  rw [sum_boole, sum_boole]
  have he := sum_filter_add_sum_filter_not univ (fun i => p i ≤ c) (fun _ => (1:ℕ))
  simp only [not_le, sum_const, smul_eq_mul, mul_one, card_univ, hc] at he
  exact_mod_cast balanced_product he hab hba

theorem excess_le (hk : 1 ≤ κ) (p : ι → ℕ) (hp : ∀ i, p i ≤ d)
    (hc : Fintype.card ι = a + b) (hab : a ≤ b) (hba : b ≤ a+1) :
    excess κ p ≤ (a : ℝ) * b * bonus κ d := by
  let l (c : ℕ) (i : ι) := if p i ≤ c then (1:ℝ) else 0
  let r (c : ℕ) (i : ι) := if c < p i then (1:ℝ) else 0
  let w (c : ℕ) := bonus κ (c+1) - bonus κ c
  calc
    _ ≤ ∑ i, ∑ j, ∑ c ∈ range d, l c i * r c j * w c :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => pair_cut hk _ _ (hp j)
    _ = ∑ c ∈ range d, (∑ i, l c i) * (∑ j, r c j) * w c := by
      simp_rw [sum_comm (s := univ) (t := range d)]
      simp only [sum_mul, mul_sum]
      exact sum_congr rfl fun c _ => sum_comm
    _ ≤ ∑ c ∈ range d, (a : ℝ) * b * w c := by
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (cut_bound p hc hab hba c) ?_
      exact sub_nonneg.mpr (sub_le_sub (pow_le_pow_right₀ hk (Nat.le_succ c)) le_rfl)
    _ = _ := by
      unfold w
      rw [← mul_sum, sum_range_sub, bonus_zero, sub_zero]

/-- Contribution of one movable token against one fixed token at each position. -/
def row (κ : ℝ) (d x : ℕ) :=
  (∑ i : Fin (d+1), bonus κ (x-i.val)) + ∑ i : Fin (d+1), bonus κ (i.val-x)

def partialRow (κ : ℝ) (n : ℕ) := ∑ i ∈ range n, bonus κ (i+1)

private theorem row_eq {x : ℕ} (hx : x ≤ d) :
    row κ d x = partialRow κ x + partialRow κ (d-x) := by
  unfold row partialRow
  rw [Fin.sum_univ_eq_sum_range (fun i => bonus κ (x-i)),
      Fin.sum_univ_eq_sum_range (fun i => bonus κ (i-x))]
  congr 1
  · calc
      _ = ∑ i ∈ range (x+1), bonus κ (x-i) := by
        symm
        exact sum_subset (range_mono (by omega)) fun i _ hi => by
          rw [mem_range] at hi
          rw [Nat.sub_eq_zero_of_le (by omega), bonus_zero]
      _ = ∑ i ∈ range (x+1), bonus κ i := sum_range_reflect _ _
      _ = _ := by rw [sum_range_succ', bonus_zero, add_zero]
  · have he : d+1 = x+1+(d-x) := by omega
    rw [he, sum_range_add]
    have hz : (∑ i ∈ range (x+1), bonus κ (i-x)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      rw [Nat.sub_eq_zero_of_le (by omega), bonus_zero]
    rw [hz, zero_add]
    exact sum_congr rfl fun i _ => by rw [show x+1+i-x = i+1 by omega]

theorem row_le (hk : 1 ≤ κ) {x : ℕ} (hx : x ≤ d) : row κ d x ≤ partialRow κ d := by
  rw [row_eq hx, show partialRow κ d = partialRow κ x +
      ∑ i ∈ range (d-x), bonus κ (x+i+1) from by
        simpa only [partialRow, Nat.add_sub_of_le hx] using
          sum_range_add (fun i => bonus κ (i+1)) x (d-x)]
  exact add_le_add le_rfl (sum_le_sum fun i _ =>
    sub_le_sub (pow_le_pow_right₀ hk (by omega : i+1 ≤ x+i+1)) le_rfl)

def withFixed (d : ℕ) (p : ι → ℕ) : Fin (d+1) ⊕ ι → ℕ := Sum.elim Fin.val p

theorem decompose (p : ι → ℕ) :
    excess κ (withFixed d p) = excess κ (Fin.val : Fin (d+1) → ℕ) +
      (∑ i, row κ d (p i)) + excess κ p := by
  simp only [excess, withFixed, row, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    sum_add_distrib]
  rw [sum_comm (s := (univ : Finset (Fin (d+1)))) (t := (univ : Finset ι))]
  ring

def ends (d a b : ℕ) : Fin a ⊕ Fin b → ℕ := Sum.elim (fun _ => 0) (fun _ => d)

def middle (d a b : ℕ) := withFixed d (ends d a b)

theorem middle_excess (d a b : ℕ) :
    excess κ (middle d a b) = excess κ (Fin.val : Fin (d+1) → ℕ) +
      ((a:ℝ) + b) * partialRow κ d + (a:ℝ) * b * bonus κ d := by
  have hz : row κ d 0 = partialRow κ d := by
    rw [row_eq (Nat.zero_le d), Nat.sub_zero]
    simp [partialRow]
  have hd : row κ d d = partialRow κ d := by
    rw [row_eq (le_refl d), Nat.sub_self]
    simp [partialRow]
  rw [middle, decompose]
  simp [excess, Fintype.sum_sum_type, ends, hz, hd]
  ring

private theorem withFixed_le (hk : 1 ≤ κ) (p : ι → ℕ) (hp : ∀ i, p i ≤ d)
    (hc : Fintype.card ι = a + b) (hab : a ≤ b) (hba : b ≤ a+1) :
    excess κ (withFixed d p) ≤ excess κ (middle d a b) := by
  rw [decompose, middle_excess]
  refine add_le_add (add_le_add le_rfl ?_) (excess_le hk p hp hc hab hba)
  simpa [hc] using sum_le_sum (s := univ) (fun i _ => row_le hk (hp i))

/-- For any surjective boundary count with d splits and a+b unsplit levels,
a consecutive block with a levels before and b after maximizes W when
a ≤ b ≤ a+1. Includes d = 0 and κ = 1. -/
theorem middle_placement (hk : 1 ≤ κ) (p : ι → Fin (d+1)) (hp : Function.Surjective p)
    (hc : Fintype.card ι = d+1+(a+b)) (hab : a ≤ b) (hba : b ≤ a+1) :
    W κ (fun i => (p i).val) ≤ W κ (middle d a b) := by
  classical
  let f := Function.surjInv hp
  let extra := {i // i ∉ Set.range f}
  let e : Fin (d+1) ⊕ extra ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective f (Function.rightInverse_surjInv hp).injective)
      (Equiv.refl extra)).trans (Equiv.sumCompl (· ∈ Set.range f))
  have he := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_fin, hc] at he
  let q (i : extra) := (p i.val).val
  have heq (i) : (p (e i)).val = withFixed d q i := by
    cases i with
    | inl k => exact congrArg Fin.val (Function.rightInverse_surjInv hp k)
    | inr k => rfl
  have hex : excess κ (fun i => (p i).val) = excess κ (withFixed d q) := by
    symm
    refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
    simp only [heq]
  unfold W
  rw [hex, hc, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
  exact add_le_add le_rfl (withFixed_le hk q (fun i => Nat.le_of_lt_succ (p i.val).isLt)
    (by omega) hab hba)

end Distinctions.Autonomy.Placement
