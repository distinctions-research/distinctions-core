module

public import Distinctions.Observer.WitnessMergePin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Counting isolated starts

With uniform independent input colors, any center admitting an inverse
view of b sites fires at every binary date with probability at least
3 / 4^b. Only that center needs a local readback in the counting step.
-/

namespace Distinctions.Observer.WitnessMerge.Shield

open Finset Seven

variable {I : Type} {b : ℕ} (G : Gates (I × Fin b)) (R : Readback G)

def singleton (j : Fin b) (c : Fin 3) : Input b :=
  fun k => if k = j then Fin.succ c else 0

theorem singleton_distinct (j : Fin b) : Function.Injective (singleton j) := by
  intro u v e
  have h := congrFun e j
  simp [singleton] at h
  exact h

theorem covered (x : I → Input b) (i : I) (n : ℕ) :
    (∑ c : Fin 3, if x i = singleton R.center c then (1:ℝ) else 0) ≤
      if masks G (colorsOf x) n (i,R.center) = true then 1 else 0 := by
  by_cases h : ∃ c, x i = singleton R.center c
  · obtain ⟨c,hc⟩ := h
    have hit : x i R.center ≠ 0 := by simp [hc,singleton]
    have alone : ∀ j, j ≠ R.center → x i j = 0 := by
      intro j hj; simp [hc,singleton,hj]
    rw [if_pos (fixed G R x i hit alone n),
      sum_eq_single_of_mem c (mem_univ _),if_pos hc]
    intro k _ ne
    exact if_neg (fun e => ne (singleton_distinct R.center (e.symm.trans hc)))
  have none : ∀ c, x i ≠ singleton R.center c := not_exists.mp h
  simp only [if_neg (none _), sum_const_zero]
  split <;> norm_num

variable [Fintype I] [DecidableEq I]

/-- Count inputs with a given b-site word at a specified block. -/
theorem one_block (i : I) (a : Input b) :
    (Fintype.card (I → Input b) : ℝ) =
      4^b * (∑ x : I → Input b, if x i = a then (1:ℝ) else 0) := by
  classical
  let e := Equiv.piSplitAt i (fun _ => Input b)
  let t (x : Input b × ({j : I // j ≠ i} → Input b)) := if x.1 = a then (1:ℝ) else 0
  rw [Fintype.card_congr e, Fintype.sum_equiv e
    (fun x => if x i = a then (1:ℝ) else 0) t (fun _ => rfl),
    Fintype.card_prod, Fintype.sum_prod_type, sum_comm]
  simp [t,Input,Color,Fintype.card_fun]

/-- A pointwise-in-time activity floor independent of the size of the ring. -/
theorem island_floor (i : I) (n : ℕ) :
    3 * (Fintype.card (I → Input b) : ℝ) ≤ 4^b *
      (∑ x : I → Input b, if masks G (colorsOf x) n (i,R.center) = true then (1:ℝ) else 0) := by
  have h := sum_le_sum (s := univ) fun x _ => covered G R x i n
  rw [sum_comm] at h
  have d := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4^b by positivity)
  rw [mul_sum] at d
  simp_rw [← one_block i] at d
  simpa using d

end Distinctions.Observer.WitnessMerge.Shield
