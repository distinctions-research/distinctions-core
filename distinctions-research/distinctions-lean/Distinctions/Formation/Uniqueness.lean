module

public import Distinctions.Formation.Finite
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniqueness of the four-slot Bellman certificate

Lift the integer check to real-valued functions on all configurations.
At a positive maximum of the difference of two solutions, minimize
occupancy. A single death then gives a strictly positive contribution
to the difference of the losses, while no birth can offset it.
-/

namespace Distinctions.Formation

noncomputable section

private def total (f : Fin 4 → ℝ) := (sites.map f).sum

private theorem total_le {f h : Fin 4 → ℝ} (hle : ∀ i, f i ≤ h i) :
    total f ≤ total h := by
  unfold total
  induction sites with
  | nil => exact le_rfl
  | cons i t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hle _) ih

private theorem total_lt {f h : Fin 4 → ℝ} (hle : ∀ i, f i ≤ h i)
    (hlt : ∃ i, f i < h i) : total f < total h := by
  have aux (s : List (Fin 4)) (i : Fin 4) (hi : i ∈ s) (ht : f i < h i) :
      (s.map f).sum < (s.map h).sum := by
    induction s with
    | nil => simp at hi
    | cons j t ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hi with rfl | hi
      · apply add_lt_add_of_lt_of_le ht
        clear ih hi
        induction t with
        | nil => exact le_rfl
        | cons k s ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hle _) ih
      · exact add_lt_add_of_le_of_lt (hle _) (ih hi)
  obtain ⟨i, hi⟩ := hlt
  exact aux sites i ((by decide : ∀ j : Fin 4, j ∈ sites) i) hi

private def deathGap (u : Config → ℝ) (g : Config) (i : Fin 4) :=
  if atSite g i = 0 then 0 else u g - u (edit g i 0)

private def birthGap (u : Config → ℝ) (g : Config) (i j k : Fin 4) (v : Slot) :=
  (birthWeight g i j k v : ℝ) * (u g - u (edit g k v))

/-- Real extension of `loss`, retaining the common rate multiplier 1600. -/
def realLoss (u : Config → ℝ) (g : Config) : ℝ :=
  1600 * total (deathGap u g) + total fun i => total fun j => total fun k =>
    birthGap u g i j k 1 + birthGap u g i j k 2

def Solves (u : Config → ℝ) : Prop :=
  ∀ g, (2 ≤ active g → realLoss u g = 1600) ∧ (active g ≤ 1 → u g = 0)

private theorem scaled_total {f : Fin 4 → ℝ} {w : Fin 4 → ℤ}
    (h : ∀ i, f i = (w i : ℝ) / denominator) :
    total f = ((sites.map w).sum : ℤ) / (denominator : ℝ) := by
  unfold total
  induction sites with
  | nil => simp
  | cons i t ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, h, ih]

private theorem scaled_loss (g : Config) :
    realLoss (fun x => (mean x : ℝ)) g = (loss numerator g : ℝ) / denominator := by
  have hb (i j k : Fin 4) (v : Slot) :
      birthGap (fun x => (mean x : ℝ)) g i j k v =
        (birthTerm numerator g i j k v : ℝ) / denominator := by
    simp only [birthGap, birthTerm, mean, Rat.cast_div, Rat.cast_intCast, Int.cast_mul,
      Int.cast_sub, sub_div, mul_div_assoc]
  unfold realLoss loss
  dsimp only
  rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, add_div, mul_div_assoc]
  congr 1
  · apply congrArg (fun x : ℝ => 1600 * x)
    apply scaled_total
    intro i
    simp only [deathGap, mean, Rat.cast_div, Rat.cast_intCast]
    split <;> simp [sub_div]
  · apply scaled_total
    intro i
    apply scaled_total
    intro j
    apply scaled_total
    intro k
    rw [hb, hb, Int.cast_add, add_div]

theorem mean_solves : Solves (fun g => (mean g : ℝ)) := by
  intro g
  constructor
  · intro hg
    rw [scaled_loss, (bellman g).1 hg]
    norm_num [denominator]
  · intro hg
    simp [mean, (bellman g).2 hg]

private theorem has_death {g : Config} (hg : 2 ≤ active g) :
    ∃ i : Fin 4, atSite g i ≠ 0 ∧ active (edit g i 0) < active g := by
  have h : liveConfigs.all (fun x => decide
      (∃ i : Fin 4, atSite x i ≠ 0 ∧ active (edit x i 0) < active x)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h g ((mem_live g).mpr hg))

private theorem weight_nonneg (g : Config) (i j k : Fin 4) (v : Slot) :
    0 ≤ (birthWeight g i j k v : ℝ) := by
  apply Int.cast_nonneg.mpr
  simp only [birthWeight]
  split_ifs <;> decide

private theorem strict_loss {u v : Config → ℝ} {g : Config} (hg : 2 ≤ active g)
    (hmax : ∀ x, u x - v x ≤ u g - v g)
    (hmin : ∀ x, u x - v x = u g - v g → active g ≤ active x) :
    realLoss v g < realLoss u g := by
  have hd (i : Fin 4) : deathGap v g i ≤ deathGap u g i := by
    unfold deathGap
    split
    · exact le_rfl
    · linarith only [hmax (edit g i 0)]
  have hs : ∃ i, deathGap v g i < deathGap u g i := by
    obtain ⟨i, hi, ht⟩ := has_death hg
    have h := lt_of_le_of_ne (hmax (edit g i 0)) (fun he => (not_le.mpr ht) (hmin _ he))
    refine ⟨i, ?_⟩
    simp only [deathGap, if_neg hi]
    linarith only [h]
  have hb (i j k : Fin 4) (s : Slot) : birthGap v g i j k s ≤ birthGap u g i j k s := by
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _ _ _ _)
    linarith only [hmax (edit g k s)]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (total_lt hd hs) (by norm_num))
    (total_le fun i => total_le fun j => total_le fun k => add_le_add (hb i j k 1) (hb i j k 2))

private theorem comparison {u v : Config → ℝ} (hu : Solves u) (hv : Solves v) (x : Config) :
    u x ≤ v x := by
  classical
  let D := fun g => u g - v g
  obtain ⟨y, _, hmax⟩ := Finset.univ.exists_max_image D ⟨x, Finset.mem_univ _⟩
  let S := Finset.univ.filter fun g => D g = D y
  have mem (g : Config) : g ∈ S ↔ D g = D y := by simp [S]
  obtain ⟨g, hg, hmin⟩ := S.exists_min_image active ⟨y, (mem y).mpr rfl⟩
  have he := (mem g).mp hg
  have hm (a : Config) : D a ≤ D g := (hmax a (Finset.mem_univ _)).trans_eq he.symm
  by_cases h : 2 ≤ active g
  · have hlt := strict_loss (u := u) (v := v) h hm
      (fun a ha => hmin _ ((mem a).mpr (ha.trans he)))
    rw [(hu g).1 h, (hv g).1 h] at hlt
    exact (lt_irrefl _ hlt).elim
  · have hz : active g ≤ 1 := by omega
    have hl := hm x
    simp only [D, (hu g).2 hz, (hv g).2 hz, sub_zero] at hl
    exact sub_nonpos.mp hl

/-- The checked rational vector is the unique real solution. -/
theorem unique_mean {u : Config → ℝ} (hu : Solves u) (g : Config) :
    u g = (mean g : ℝ) :=
  le_antisymm (comparison hu mean_solves g) (comparison mean_solves hu g)

theorem unique_aligned_mean {u : Config → ℝ} (hu : Solves u) :
    u (1, 1, 1, 1) = 191639237 / 123475200 := by
  rw [unique_mean hu, aligned_mean]
  norm_num

end

end Distinctions.Formation
