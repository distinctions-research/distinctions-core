module

public import Distinctions.Autonomy.Placement

@[expose] public section

/-! # Relating the boundary-token objective to the interval sum (Autonomy, pp. 8–9) -/

noncomputable section
namespace Distinctions.Autonomy.Placement
open Finset

variable {B d a b : ℕ} {κ : ℝ}

/-- p i counts split levels among the first i levels. The interval (i,j]
contains exactly p j − p i splits. -/
def intervalSum (κ : ℝ) (p : Fin (B+1) → ℕ) :=
  ∑ i, ∑ j, if i < j then κ^(p j - p i) else 0

theorem intervalSum_eq {p : Fin (B+1) → ℕ} (hp : Monotone p) :
    intervalSum κ p = W κ p := by
  have baseline : (∑ i : Fin (B+1), ∑ j : Fin (B+1), if i < j then (1:ℝ) else 0) =
      (B+1:ℝ) * B / 2 := by
    rw [sum_comm]
    have he (j : Fin (B+1)) : univ.filter (fun i => i < j) = Iio j := by ext; simp
    simp_rw [sum_boole, he, Fin.card_Iio]
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun n => n), eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show (∑ i ∈ range (B+1), i) * 2 = (B+1)*B by
      simpa using sum_range_id_mul_two (B+1))
  unfold W excess intervalSum
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← baseline,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rw [if_pos h, if_pos h, bonus]; ring
  · simp [h, Nat.sub_eq_zero_of_le (hp (le_of_not_gt h))]

/-- The d consecutive splits start immediately after the a-th level. -/
def central (d a b : ℕ) (i : Fin (d+1+(a+b))) := min d (i.val-a)

theorem central_eq (d a b : ℕ) :
    W κ (central d a b) = W κ (middle d a b) := by
  let place : (Fin (d+1) ⊕ Fin a ⊕ Fin b) → Fin (d+1+(a+b)) :=
    Sum.elim (fun i => ⟨a+i.val, by omega⟩)
      (Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨a+d+1+i.val, by omega⟩))
  have h : Function.Bijective place := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    rintro (i|i|i) (j|j|j) he <;> have he' := congrArg Fin.val he <;>
      simp only [place, Sum.elim_inl, Sum.elim_inr] at he' <;>
      first | omega | simp [Fin.ext (by omega : i.val = j.val)]
  let e := Equiv.ofBijective place h
  have he (x) : central d a b (e x) = middle d a b x := by
    change central d a b (place x) = _
    rcases x with i|i|i <;>
      simp only [central, middle, withFixed, ends, place, Sum.elim_inl, Sum.elim_inr] <;> omega
  unfold W
  rw [Fintype.card_congr e]
  congr 1
  symm
  exact Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => by simp only [he]

/-- The actual interval sum is maximized by the central block. -/
theorem optimal_intervals (hk : 1 ≤ κ) (p : Fin (d+(a+b)+1) → Fin (d+1))
    (hp : Monotone p) (hs : Function.Surjective p) (hab : a ≤ b) (hba : b ≤ a+1) :
    intervalSum κ (fun i => (p i).val) ≤
      intervalSum κ (fun i : Fin (d+(a+b)+1) => min d (i.val-a)) := by
  have hm : Monotone (fun i : Fin (d+(a+b)+1) => min d (i.val-a)) :=
    fun _ _ h => min_le_min le_rfl (Nat.sub_le_sub_right h a)
  rw [intervalSum_eq (show Monotone (fun i => (p i).val) from fun _ _ h => hp h),
    intervalSum_eq hm]
  refine (middle_placement hk p hs (by rw [Fintype.card_fin]; omega) hab hba).trans_eq ?_
  rw [← central_eq]
  generalize hn : d+(a+b)+1 = n
  have he : n = d+1+(a+b) := by omega
  rw [he]
  rfl

end Distinctions.Autonomy.Placement
