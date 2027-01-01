module

public import Small
public import Previous
public import DeleteConcentrated
public import CompactTie
public import Concentration
public import Estimates
public import Axes

@[expose] public section

open Finset
namespace Distinctions

private theorem row_entropy_nonneg {ι : Type} [Fintype ι] (a b : ι → ℝ)
    (hu : ∀ i, (a i)^2+(b i)^2=1) : 0 ≤ entropy a b := by
  unfold entropy
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  have lo : 0 ≤ (1 + (a i*a j+b i*b j))/2 := by
    linarith only [hu i, hu j, sq_nonneg (a i+a j),sq_nonneg (b i+b j)]
  have hi : (1 + (a i*a j+b i*b j))/2 ≤ 1 := by
    linarith only [hu i, hu j, sq_nonneg (a i-a j),sq_nonneg (b i-b j)]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr lo) (Real.log_nonpos lo hi)

private theorem size_gap {m t : ℝ} (hm : 7 ≤ m) (ht : t ≤ m/2) : 1 ≤ m-t := by
  linarith only [hm,ht]

private theorem gap_large {m t : ℝ} (hm : 7 ≤ m) (ht : t ≤ m/2) (hl : 1/100 < t) :
    1/100 ≤ 2*t*(m-t) := by
  have h1 : 1 ≤ m-t := by linarith only [hm, ht]
  linarith only [hl, mul_le_mul_of_nonneg_left h1 (show 0 ≤ t by linarith only [hl])]

/-- Any improvement stays uniformly away from the repeated orthonormal bases.
A nontrivial tie in the same interval forces an improvement at the smaller size. -/
theorem winner_bounds (q : ℕ) (hq : 3 ≤ q) {k : ℝ} (reg : Regime (2*(q:ℝ)+1) k)
    (p : ℝ) (hp : 0 < p) (hp' : p < 2-1/k)
    (x y : Fin (2*q+1) → ℝ) (hu : ∀ i, (x i)^2+(y i)^2=1)
    (hw : E q p x y ≤ (q:ℝ)^2+(q+1:ℝ)^2)
    (hn : E q p x y < (q:ℝ)^2+(q+1:ℝ)^2 ∨ 0 < spread q x y) :
    1/100 ≤ spread q x y ∧
    (E q p x y = (q:ℝ)^2+(q+1:ℝ)^2 → ¬ Optimal (q-1) p) := by
  let m := 2*(q:ℝ)+1
  have hm : m = (Fintype.card (Fin (2*q+1)) : ℝ) := by simp [m]
  have hm7 : 7 ≤ m := by unfold m; rcases reg with ⟨h7,_⟩ | ⟨h9,_⟩ <;> linarith
  have hk : 0 < k := by rcases reg with ⟨_,e⟩ | ⟨h9,e⟩ <;> linarith
  obtain ⟨a,b,hu',hd,ho,htm⟩ := principal_axes x y hu
  let t := ∑ i, (b i)^2
  have ht : 0 ≤ t := sum_nonneg fun i _ => sq_nonneg _
  rw [← hm] at htm
  change t ≤ m/2 at htm
  have hH := row_entropy_nonneg a b hu'
  have hupp := entropy_upper q p hp x y a b hd
  let δ := 1 - ((∑ i, a i)^2 + (∑ i, b i)^2)
  have hK : (2-p)*entropy a b ≤ δ := by
    unfold δ
    linarith only [hw, hupp]
  have hp2 : 0 ≤ 2-p := by linarith only [hp',(one_div_pos.mpr hk)]
  have hs : (∑ i, a i)^2 + (∑ i, b i)^2 ≤ 1 :=
    sub_nonneg.mp ((mul_nonneg hp2 hH).trans hK)
  have hh : ∀ i, |a i| ≤ 1 := by
    intro i
    linarith only [sq_nonneg (|a i|-1), sq_abs (a i), hu' i, sq_nonneg (b i)]
  have hpj := odd_projection q a hh
  have heq : (∑ i, (1 - (a i)^2)) = t := by
    apply sum_congr rfl
    intro i _
    linarith only [hu' i]
  rw [heq] at hpj
  have hδt : δ ≤ t := by
    unfold δ
    linarith only [hpj, sq_nonneg (∑ i, b i)]
  have hδ1 : δ ≤ 1 := sub_le_self _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsp : spread q x y = 2*t*(m-t) := by
    rw [← second_moment a b hu' ho hm (show t = _ from rfl)]
    unfold spread
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← hd i j]
    ring
  have ht0 : 0 < t := by
    rcases hn with hw' | hs'
    · unfold δ at hδt
      linarith only [hw', hupp, mul_nonneg hp2 hH, hδt]
    · rw [hsp] at hs'
      by_contra! h
      rw [le_antisymm h ht] at hs'
      norm_num at hs'
  have hHpos : 0 < entropy a b := by
    apply lt_of_lt_of_le _ (entropy_linear a b hu' ho hs hm (show t = _ from rfl))
    apply mul_pos ht0
    have ht1 : 1 ≤ m-t := size_gap hm7 htm
    linarith only [Real.log_two_gt_d9, mul_le_mul_of_nonneg_left
      ht1
      (show 0 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])]
  have hHt : entropy a b < k*δ := by
    have hlt := (mul_lt_mul_of_pos_right (show 1/k < 2-p by linarith only [hp']) hHpos).trans_le hK
    rwa [one_div, inv_mul_lt_iff₀ hk] at hlt
  obtain ⟨i,_,hc'⟩ := exists_min_image univ (fun j => |a j|) univ_nonempty
  have hc : ∀ j, |a i| ≤ |a j| := fun j => hc' j (mem_univ j)
  have hz : 1-t ≤ (a i)^2 := by
    have hti : (b i)^2 ≤ t := single_le_sum (fun j _ => sq_nonneg (b j)) (mem_univ i)
    linarith only [hti, hu' i]
  have hzt : ∀ j, (a i)^2 ≤ (a j)^2 := fun j => sq_le_sq.mpr (hc j)
  obtain ⟨hL,hQ⟩ := entropy_estimates a b hu' ho hs hm hm7 (show t = _ from rfl) htm hzt
  constructor
  · rw [hsp]
    exact gap_large hm7 htm (small_excluded reg ht0 hz hδt hHt hQ)
  · intro htie
    have hzi : (a i)^2 ≤ 1 := by linarith only [hu' i, sq_nonneg (b i)]
    obtain ⟨hst,hcon⟩ := tie_concentration reg ht0 htm (sq_nonneg _) hzi hz hδ1 hHt hL hQ
    apply delete_concentrated q hq p hp (sub_nonneg.mp hp2) x y a b hu hu' hd htie i hc
      (show t = _ from rfl) ht0 hst
    unfold δ at hcon
    linarith only [hcon]

/-- Deletion at a nontrivial critical tie separates consecutive odd sizes. -/
theorem critical_step (q : ℕ) (hq : 3 ≤ q) : critical (q-1) < critical q := by
  have hq1 : 1 ≤ q := by omega
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hkex : ∃ k, Regime (2*(q:ℝ)+1) k := by
    by_cases h : q = 3
    · exact ⟨23/5, Or.inl ⟨by norm_num [h],rfl⟩⟩
    · have h4 : (4:ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
      exact ⟨_, Or.inr ⟨by linarith only [h4],rfl⟩⟩
  obtain ⟨k,reg⟩ := hkex
  have hk : 0 < k := by rcases reg with ⟨_,e⟩ | ⟨h9,e⟩ <;> linarith
  have hpos : 0 < critical q := by
    apply lt_of_lt_of_le _ (critical_lower q hq1)
    exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith only [hq']))
  by_contra! hbad
  have hB := hbad.trans_lt (critical_previous_bound q hq reg)
  have hB2 : 2-1/k ≤ 2 := sub_le_self _ (one_div_pos.mpr hk).le
  obtain ⟨x,y,hu,htie,hspread⟩ := compact_tie q hq1 (2-1/k) hB hpos hB2
    (1/100) (by norm_num) (fun p hp hp' x y hu hw =>
      (winner_bounds q hq reg p (hpos.trans hp) hp' x y hu hw.le (Or.inl hw)).1)
  have hno := (winner_bounds q hq reg _ hpos hB x y hu htie.le
    (Or.inr (lt_of_lt_of_le (by norm_num) hspread))).2 htie
  apply hno
  rcases hbad.eq_or_lt with he | hl
  · rw [he]
    exact optimal_critical (q-1) (by omega) (hpos.trans_le hbad)
  · exact optimal_below_critical (q-1) (by omega) _ hpos hl

end Distinctions
