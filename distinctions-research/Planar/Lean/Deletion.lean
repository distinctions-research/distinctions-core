module

public import Basic

@[expose] public section

/-!
# A two-vertex deletion argument

All edge costs count each unordered pair once. The two groups have size q;
the last point is never removed. This file works for any edge costs satisfying
the squared-overlap lower bound and the tie equation.
-/
noncomputable section
open Finset
namespace Distinctions

/-- A concentrated tie gives a strict improvement in the average deletion cost. -/
theorem deletion_gain {q C L D R2 : ℝ} (hq : 3 ≤ q)
    (hR : 12/5*D < R2) (hD : 0 ≤ D) (hL : L ≤ q*D/2 - R2/8)
    (hC : R2/4 ≤ C-L) : 0 < (q-1)*(C-L) - L := by
  have h1 := mul_lt_mul_of_pos_left hR (show 0 < 2*q - 1 by linarith only [hq])
  have h2 := mul_nonneg (sub_nonneg.mpr hq) hD
  have h3 := mul_le_mul_of_nonneg_left hC (show 0 ≤ q-1 by linarith only [hq])
  linarith only [h1, h2, h3, hL]

/-- With l and r the total off-diagonal expenses incident to each vertex,
deleting i,j saves l i + r j minus their common edge. The sum over all q²
pairs is strictly greater than the saving required to beat the repeated
configuration at size 2q−1. -/
theorem deletion_exists {q : ℕ} (hq : 3 ≤ q) (l r : Fin q → ℝ)
    (cross : Fin q → Fin q → ℝ) {C L D R2 : ℝ}
    (hrows : (∑ i, l i) + (∑ j, r j) = 2*(q:ℝ)^2 - q - L + C)
    (hcross : (∑ i, ∑ j, cross i j) = C)
    (hR : 12/5*D < R2) (hD : 0 ≤ D) (hL : L ≤ (q:ℝ)*D/2 - R2/8)
    (hC : R2/4 ≤ C-L) :
    ∃ i j, 2*(q:ℝ)-1 < l i + r j - cross i j := by
  have hg := deletion_gain (show (3 : ℝ) ≤ q by exact_mod_cast hq) hR hD hL hC
  by_contra! h
  have hh := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => h i j))
  have count (v : ℝ) : (∑ _ : Fin q, v) = (q:ℝ)*v := by simp
  simp only [sum_add_distrib, sum_sub_distrib, count, ← mul_sum, hcross] at hh
  have hw := congrArg (fun x : ℝ => (q:ℝ) * x) hrows
  linarith only [hg, hh, hw]

/-- Sum the lower bound from squared overlaps. The coordinates are doubled
circle coordinates. Both groups may be the same group. -/
private theorem charge_lower {q : ℕ} (x y u v : Fin q → ℝ) (w : Fin q → Fin q → ℝ)
    (hw : ∀ i j, 1 + x i * u j + y i * v j ≤ 2 * w i j) :
    (q:ℝ)^2 + (∑ i, x i) * (∑ j, u j) + (∑ i, y i) * (∑ j, v j) ≤
      2 * (∑ i, ∑ j, w i j) := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => hw i j))
  have count (s : ℝ) : (∑ _ : Fin q, s) = (q:ℝ)*s := by simp
  simp only [sum_add_distrib, count, ← mul_sum, ← sum_mul] at h
  linarith only [h]

/-- The left and right arrays P,Q are group edge costs, with diagonal one.
The array W records cross costs. The costs f and g are for the edges to the
exceptional vertex. Symmetry and the diagonal convention are needed only
to interpret the conclusion as the cost saved by deleting two points.

The gap on the axial deficit is the geometric input. For frame energies
with p ≤ 2 each lower bound follows from squared overlaps. -/
theorem deletion_from_edges {q : ℕ} (hq : 3 ≤ q)
    (x y u v f g : Fin q → ℝ) (P Q W : Fin q → Fin q → ℝ)
    (hP : ∀ i j, 1 + x i * x j + y i * y j ≤ 2 * P i j)
    (hQ : ∀ i j, 1 + u i * u j + v i * v j ≤ 2 * Q i j)
    (hW : ∀ i j, 1 + x i * u j + y i * v j ≤ 2 * W i j)
    (htie : ((∑ i, ∑ j, P i j) + (∑ i, ∑ j, Q i j))/2 +
        (∑ i, ∑ j, W i j) + (∑ i, f i) + (∑ i, g i) = (q:ℝ)^2 + q)
    {D : ℝ} (hD : 0 ≤ D) (hDef : D = 2*(q:ℝ) - (∑ i, x i) + (∑ i, u i))
    (hgap : 12/5*D < ((∑ i, y i) + (∑ i, v i))^2) :
    ∃ i j, 2*(q:ℝ) - 1 <
      ((∑ k, P i k) + (∑ k, W i k) + f i - 1) +
      ((∑ k, Q j k) + (∑ k, W k j) + g j - 1) - W i j := by
  let L := (q:ℝ)^2 - ((∑ i, ∑ j, P i j) + (∑ i, ∑ j, Q i j))/2
  let C := ∑ i, ∑ j, W i j
  let R2 := ((∑ i, x i) + (∑ i, u i))^2 + ((∑ i, y i) + (∑ i, v i))^2
  have hp := charge_lower x y x y P hP
  have hq' := charge_lower u v u v Q hQ
  have hw := charge_lower x y u v W hW
  have hc : R2/4 ≤ C-L := by
    dsimp only [R2, C, L]
    linarith only [hp, hq', hw]
  have hl : L ≤ (q:ℝ)*D/2 - R2/8 := by
    dsimp only [R2, L]
    rw [hDef]
    linarith only [hp, hq', sq_nonneg ((∑ i, x i) - (∑ i, u i) - 2*(q:ℝ)),
      sq_nonneg ((∑ i, y i) - (∑ i, v i))]
  have hr : 12/5*D < R2 := by
    exact lt_of_lt_of_le hgap (le_add_of_nonneg_left (sq_nonneg _))
  apply deletion_exists hq
    (fun i => (∑ k, P i k) + (∑ k, W i k) + f i - 1)
    (fun j => (∑ k, Q j k) + (∑ k, W k j) + g j - 1) W _ rfl hr hD hl hc
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [show (∑ _ : Fin q, (1:ℝ)) = q by simp, sum_comm (f := fun j i => W i j)]
  dsimp only [L]
  linarith only [htie]

end Distinctions
