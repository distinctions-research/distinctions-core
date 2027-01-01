module

public import Axes
public import Estimates
public import Parity
public import Upper

@[expose] public section

/-! A lower bound valid for every odd size, strong enough to separate
the critical exponents at three and five vectors. -/
namespace Distinctions
open Finset

private theorem log_coeff_pos {m : ℝ} (hm : 3 ≤ m) :
    0 < m * Real.log 2 - 1 := by
  have hL : 0 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_right hm hL, Real.log_two_gt_d9]

private theorem entropy_to_deficit {m t δ H : ℝ} (hm : 3 ≤ m) (ht : 0 ≤ t)
    (htm : t ≤ m/2) (hδ1 : δ ≤ 1) (hδt : δ ≤ t)
    (hh : t*(Real.log 2*(m-t) - (1-Real.log 2)) ≤ H) :
    (m*Real.log 2 - 1)*δ ≤ H := by
  have hL : 0 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hK := (log_coeff_pos hm).le
  rcases le_total t 1 with ht1 | ht1
  · linarith only [hh, mul_le_mul_of_nonneg_left hδt hK,
      mul_nonneg (mul_nonneg hL ht) (sub_nonneg.mpr ht1)]
  · have haux : 0 ≤ Real.log 2*(m-t)-1 := by
      have hmt : 3/2 ≤ m-t := by linarith only [htm,hm]
      linarith only [mul_le_mul_of_nonneg_left hmt hL, Real.log_two_gt_d9]
    linarith only [hh, mul_le_mul_of_nonneg_left hδ1 hK,
      mul_nonneg (sub_nonneg.mpr ht1) haux]

theorem critical_entropy_lower (q : ℕ) (hq : 1 ≤ q) :
    2-1/((2*(q:ℝ)+1)*Real.log 2 - 1) ≤ critical q := by
  unfold critical
  apply le_csSup
  · refine ⟨2, ?_⟩
    intro p hp
    exact le_of_not_gt fun h => two_not_optimal q hq (hp 2 (by norm_num) h)
  intro p hp hbound x y hu
  let m := 2*(q:ℝ)+1
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hm : 3 ≤ m := by dsimp [m]; linarith only [hq']
  have hK := log_coeff_pos hm
  have hh : 1/(m*Real.log 2-1) < 2-p := by dsimp [m]; linarith only [hbound]
  have hp2 : 0 ≤ 2-p := (one_div_pos.mpr hK).le.trans hh.le
  obtain ⟨a,b,hab,hd,ho,hhalf⟩ := principal_axes x y hu
  have hE := entropy_upper q p hp x y a b hd
  rcases le_total 1 ((∑ i, a i)^2 + (∑ i, b i)^2) with hs | hs
  · have hH : 0 ≤ entropy a b := by
      unfold entropy
      refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
      have hlo : 0 ≤ (1+(a i*a j+b i*b j))/2 := by
        linarith only [hd i j,sq_nonneg (x i*x j+y i*y j)]
      have hhi : (1+(a i*a j+b i*b j))/2 ≤ 1 := by
        linarith only [hab i,hab j,sq_nonneg (a i-a j),sq_nonneg (b i-b j)]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hlo) (Real.log_nonpos hlo hhi)
    linarith only [hE,hs,mul_nonneg hp2 hH]
  let t := ∑ i, (b i)^2
  let δ := 1 - ((∑ i, a i)^2 + (∑ i, b i)^2)
  have hcard : m = (Fintype.card (Fin (2*q+1)):ℝ) := by simp [m]
  rw [← hcard] at hhalf
  have hlin := entropy_linear a b hab ho hs hcard (rfl : t = _)
  have ht : 0 ≤ t := sum_nonneg fun i _ => sq_nonneg _
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr hs
  have hδ1 : δ ≤ 1 := sub_le_self _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hδt : δ ≤ t := by
    have hproj := odd_projection q a (fun i => abs_le.mpr
      ⟨by linarith only [hab i,sq_nonneg (b i),sq_nonneg (a i+1)],
       by linarith only [hab i,sq_nonneg (b i),sq_nonneg (a i-1)]⟩)
    have hdef : (∑ i, (1-(a i)^2)) = t := sum_congr rfl fun i _ => by
      linarith only [hab i]
    rw [hdef] at hproj
    dsimp [δ]
    linarith only [hproj, sq_nonneg (∑ i, b i)]
  have hfin := entropy_to_deficit hm ht hhalf hδ1 hδt hlin
  have hgap := (div_le_iff₀ hK).mp hh.le
  have hfinal : δ ≤ (2-p)*entropy a b := by
    linarith only [mul_le_mul_of_nonneg_left hfin hp2,
      mul_le_mul_of_nonneg_right hgap hδ0]
  dsimp [δ] at hfinal
  linarith only [hfinal,hE]

theorem critical_two_ge : (159/100:ℝ) ≤ critical 2 := by
  apply le_trans _ (critical_entropy_lower 2 (by decide))
  push_cast
  rw [le_sub_comm]
  apply (div_le_iff₀ (by linarith [Real.log_two_gt_d9])).mpr
  linarith [Real.log_two_gt_d9]

end Distinctions
