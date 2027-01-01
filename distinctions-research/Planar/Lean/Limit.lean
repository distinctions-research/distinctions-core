module

public import Parity
public import Upper

@[expose] public section

/-!
# The limit in Ben-Av et al., Conjecture 3.3

The proof does not require a structural theorem for the minimizers.
Double each angle, project the odd collection onto each of its own elements,
and charge for each projection's failure to be a sign.
-/
noncomputable section
open Filter Topology Finset
namespace Distinctions

/-- Lower minorant for one pair, expressed in the doubled inner product w. -/
private theorem pair_bound (d w m p : ℝ) (hm : 0 < m)
    (hw : |w| ≤ 1) (hd : 2*d^2 = 1+w)
    (hp : 0 < p) (hpm : p ≤ 2 - 4/m) :
    1 + w + (1 - w^2)/m ≤ 2*|d|^p := by
  have hw' := abs_le.mp hw
  have hd1 : d^2 ≤ 1 := by linarith
  have h0 : 0 ≤ 1-d^2 := by linarith
  have haux : (d^2:ℝ) + (2/m)*(1-d^2)*d^2 ≤ (d^2:ℝ)^(p/2) := by
    rcases (sq_nonneg d).eq_or_lt with dz|dp
    · rw [← dz, Real.zero_rpow (by positivity : (p:ℝ)/2 ≠ 0)]
      simp
    have hl := Real.log_le_sub_one_of_pos dp
    have hlt : (2/m)*(1-d^2) ≤ Real.log (d^2) * (p/2-1) := by
      have a : 2/m ≤ 1 - p/2 := by
        rw [div_eq_mul_inv (4:ℝ)] at hpm
        rw [div_eq_mul_inv (2:ℝ)]; linarith only [hpm]
      have h := mul_le_mul a (show 1-d^2 ≤ -Real.log (d^2) by linarith)
        h0 (by linarith [show 0 < 2 / m by positivity] : 0 ≤ 1-p/2)
      linarith only [h]
    have h := mul_le_mul_of_nonneg_right
      (le_trans (add_le_add_left hlt 1) (Real.add_one_le_exp _)) dp.le
    rw [show (d^2:ℝ)^(p/2) = Real.exp (Real.log (d^2) * (p/2-1)) * d^2 from by
      rw [Real.rpow_def_of_pos dp, show Real.log (d^2) * (p/2) =
        Real.log (d^2) * (p/2-1) + Real.log (d^2) by ring, Real.exp_add, Real.exp_log dp]]
    linarith only [h]
  have heq : |d| ^ p = (d^2:ℝ)^(p/2) := by
    rw [← sq_abs d, ← Real.rpow_natCast_mul (abs_nonneg d)]
    norm_num; ring_nf
  rw [heq, show w = 2*d^2-1 by linarith]
  rw [div_eq_mul_inv _ m]; rw [div_eq_mul_inv _ m] at haux
  linarith only [haux]

private theorem unit_dot_bound {x y a b : ℝ} (hu : x^2+y^2=1) :
    (x*a+y*b)^2 ≤ a^2+b^2 := by
  have h := congrArg (fun t : ℝ => t * (a^2+b^2)) hu
  linarith only [h, sq_nonneg (x*b-y*a)]

/-- The parity defect applies along *every* direction of the doubled frame. -/
private theorem row_defect (q : ℕ) (a b : Fin (2*q+1) → ℝ)
    (h : ∀ i, (a i)^2 + (b i)^2 = 1) (i : Fin (2*q+1)) :
    1 ≤ (∑ j, a j)^2 + (∑ j, b j)^2 +
      ∑ j, (1 - (a i*a j + b i*b j)^2) := by
  have hab (j : Fin (2*q+1)) : |a i*a j + b i*b j| ≤ 1 := by
    have he := unit_dot_bound (a:=a j) (b:=b j) (h i)
    rw [h j] at he
    nlinarith [sq_abs (a i*a j + b i*b j)]
  have ht := odd_projection q _ hab
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at ht
  exact ht.trans (add_le_add_left (unit_dot_bound (h i)) _)

/-- A dimension-two bound with an elementary parity proof. -/
theorem optimal_below (q : ℕ) (p : ℝ) (hp : 0 < p)
    (hpm : p ≤ 2 - 4/(2*(q:ℝ)+1)) : Optimal q p := by
  intro x y u
  let m : ℝ := 2*(q:ℝ)+1
  have hm : 0 < m := by unfold m; positivity
  let a := fun i => (x i)^2 - (y i)^2
  let b := fun i => 2 * x i * y i
  let w := fun i j => a i*a j + b i*b j
  let s : ℝ := (∑ i, a i)^2 + (∑ i, b i)^2
  let l := fun i => ∑ j, (1-(w i j)^2)
  have hu (i) : (a i)^2 + (b i)^2 = 1 := by
    dsimp [a,b]
    linear_combination ((x i)^2 + (y i)^2 + 1) * u i
  have hpair (i j) :
      1 + w i j + (1 - (w i j)^2)/m ≤ 2*|x i*x j + y i*y j|^p := by
    apply pair_bound _ _ _ _ hm _ _ hp hpm
    · have hs := unit_dot_bound (a:=a j) (b:=b j) (hu i)
      rw [hu j] at hs
      unfold w
      nlinarith [sq_abs (a i*a j + b i*b j)]
    · dsimp [w,a,b]
      linear_combination ((x j)^2 + (y j)^2) * u i + u j
  have rows (i) : (1-s)/m ≤ l i/m :=
    div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr (row_defect q a b hu i)) hm.le
  have count (r : ℝ) : (∑ _ : Fin (2*q+1), r) = m*r := by
    simp [m]
  have bound : 1-s ≤ ∑ i, l i/m := by
    have aa := sum_le_sum (s:=univ) (fun i _ => rows i)
    rw [count, mul_div_cancel₀ _ hm.ne'] at aa
    exact aa
  have hsum : (∑ i, ∑ j, w i j) = s := by
    simp only [w, s, sum_add_distrib, ← mul_sum, ← sum_mul, sq]
  have houter := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => hpair i j))
  simp only [sum_add_distrib, div_eq_mul_inv _ m, ← sum_mul, ← mul_sum, count] at houter
  rw [hsum] at houter
  simp only [div_eq_mul_inv _ m, ← sum_mul] at bound
  dsimp [l] at bound
  unfold E
  dsimp [m] at houter bound
  linarith only [houter, bound]

private theorem critical_bdd (q : ℕ) (hq : 1 ≤ q) :
    ∀ p : ℝ, (∀ u : ℝ, 0 < u → u < p → Optimal q u) → p ≤ 2 := by
  intro p h
  exact le_of_not_gt fun hp => two_not_optimal q hq (h 2 (by norm_num) hp)

theorem critical_le_two (q : ℕ) (hq : 1 ≤ q) : critical q ≤ 2 := by
  unfold critical
  exact csSup_le ⟨0, fun _ h h' => False.elim (not_lt.mpr h.le h')⟩ (critical_bdd q hq)

theorem critical_lower (q : ℕ) (hq : 1 ≤ q) :
    2 - 4/(2*(q:ℝ)+1) ≤ critical q := by
  unfold critical
  exact le_csSup ⟨2, fun {p} hp => critical_bdd q hq p hp⟩
    (fun u hu hu' => optimal_below q u hu hu'.le)

/-- Limit clause of Conjecture 3.3, with q tending to infinity through naturals. -/
theorem critical_tendsto_two : Tendsto critical atTop (𝓝 2) := by
  have ht : Tendsto (fun q : ℕ => 2*(q:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun q : ℕ => (q:ℝ)) _ tendsto_natCast_atTop_atTop
    intro q
    linarith [Nat.cast_nonneg (α:=ℝ) q]
  have h : Tendsto (fun q : ℕ => 2 - 4/(2*(q:ℝ)+1)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x:=(2:ℝ))).sub
      ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop ht)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    ((eventually_ge_atTop 1).mono critical_lower) ((eventually_ge_atTop 1).mono critical_le_two)

end Distinctions
