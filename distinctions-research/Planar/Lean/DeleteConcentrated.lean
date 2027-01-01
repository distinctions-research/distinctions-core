module

public import SplitSigns
public import DeletePair
public import Transverse

@[expose] public section

/-!
# A concentrated tie is incompatible with optimality at the previous size

The premise about the sum of the doubled coordinates is the numeric
conclusion of the concentration argument.
-/
open Finset
namespace Distinctions

/-- Express the axial deficit off the exceptional point in the split indexing. -/
private theorem regroup_deficit {q : ℕ} (a : Fin (2*q+1) → ℝ)
    (e : Split q ≃ Fin (2*q+1))
    (hl : ∀ j : Fin q, 0 ≤ a (e (leftPt j)))
    (hr : ∀ j : Fin q, a (e (rightPt j)) ≤ 0) :
    (∑ j, (1-|a j|)) - (1-|a (e none)|) =
      2*(q:ℝ) - (∑ i : Fin q, a (e (leftPt i))) + (∑ i : Fin q, a (e (rightPt i))) := by
  rw [← e.sum_comp (fun j => 1 - |a j|), sum_split]
  have ha (j : Fin q) : |a (e (leftPt j))| = a (e (leftPt j)) := abs_of_nonneg (hl j)
  have hb (j : Fin q) : |a (e (rightPt j))| = -a (e (rightPt j)) := abs_of_nonpos (hr j)
  simp only [ha, hb, sum_sub_distrib, sum_neg_distrib]
  rw [show (∑ _ : Fin q, (1:ℝ)) = q by simp]
  ring

/-- A minimum absolute axial component controls the total deficit. -/
private theorem deficit_bound {q : ℕ} (a b : Fin (2*q+1) → ℝ)
    (hu : ∀ i, (a i)^2+(b i)^2=1) (i : Fin (2*q+1))
    (hc : ∀ j, |a i| ≤ |a j|) (ha : ∀ j, |a j| ≤ 1) :
    (1 + |a i|) * ((∑ j, (1-|a j|)) - (1-|a i|)) ≤
      (∑ j, (b j)^2) - (b i)^2 := by
  rw [← sum_erase_eq_sub (mem_univ i), ← sum_erase_eq_sub (mem_univ i), mul_sum]
  apply sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_right (hc j) (sub_nonneg.mpr (ha j))
  linarith only [h, hu j, sq_abs (a j)]

/-- The previous-size contradiction from the strong tie concentration bound. -/
theorem delete_concentrated (q : ℕ) (hq : 3 ≤ q) (p : ℝ) (hp : 0 < p) (hp2 : p ≤ 2)
    (x y a b : Fin (2*q+1) → ℝ) (hu : ∀ i, (x i)^2+(y i)^2=1)
    (hu' : ∀ i, (a i)^2+(b i)^2=1)
    (hd : ∀ i j, 1 + a i * a j + b i * b j = 2*(x i*x j + y i*y j)^2)
    (htie : E q p x y = (q:ℝ)^2+(q+1:ℝ)^2)
    (i : Fin (2*q+1)) (hc : ∀ j, |a i| ≤ |a j|)
    {t : ℝ} (hte : t = ∑ j, (b j)^2) (ht0 : 0 < t) (ht : t < 6/5)
    (hcon : (∑ j, a j)^2 + (∑ j, b j)^2 < 1 - t + t*(4/25 - 73/1000* (a i)^2)*min t 1)
    :
    ¬ Optimal (q-1) p := by
  have ha (j) : |a j| ≤ 1 := by
    linarith only [sq_nonneg (|a j|-1), sq_abs (a j), hu' j, sq_nonneg (b j)]
  let D := (∑ j, (1-|a j|)) - (1-|a i|)
  have hD0 : 0 ≤ D := by
    dsimp only [D]
    rw [← sum_erase_eq_sub (mem_univ i)]
    exact sum_nonneg fun j _ => sub_nonneg.mpr (ha j)
  have hD : (1+|a i|)*D ≤ t - (b i)^2 := by
    rw [hte]
    exact deficit_bound a b hu' i hc ha
  have hc' : |a i|^2 + (b i)^2 = 1 := by rw [sq_abs, hu']
  have he : 4/25 - 73/1000*(a i)^2 ≤ 4/25 - 73/1000*|a i|^2 := by rw [sq_abs]
  obtain ⟨hb, hgap⟩ := transverse_gap (abs_nonneg (a i)) hc' ht0 ht hD0 hD
    (abs_ge_deficit a ha i) he hcon
  dsimp only [D] at hb
  obtain ⟨e, hnone, hl, hr⟩ := split_equiv a b hu' i hc (by linarith only [hb])
  have reindexed : (∑ i, ∑ j, |x (e i)*x (e j) + y (e i)*y (e j)| ^ p) =
      (q:ℝ)^2 + (q+1:ℝ)^2 := by
    calc
      _ = E q p x y := by
        unfold E
        apply Fintype.sum_equiv e
        intro i
        exact e.sum_comp (fun j => |x (e i)*x j + y (e i)*y j| ^ p)
      _ = _ := htie
  have hDef := regroup_deficit a e hl hr
  rw [hnone] at hDef
  apply deletion_suboptimal hq hp hp2 (x ∘ e) (y ∘ e) (a ∘ e) (b ∘ e)
    (fun i => hu _) (fun i j => hd _ _) reindexed hD0 hDef
  have hsum := e.sum_comp b
  rw [sum_split, hnone] at hsum
  have hbr : (∑ j, b j) - b i =
      (∑ j : Fin q, b (e (leftPt j))) + (∑ j : Fin q, b (e (rightPt j))) := by
    linarith only [hsum]
  rw [hbr] at hgap
  exact hgap

end Distinctions
