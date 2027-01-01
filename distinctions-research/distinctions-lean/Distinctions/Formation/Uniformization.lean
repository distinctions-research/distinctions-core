module

public import Distinctions.Formation.Uniqueness
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Uniformization of the four-slot chain

The rate-50 clock includes virtual self transitions. All states with at
most one occupied slot are absorbing. The matrix is stochastic on all
81 configurations. On the live rows its generator is exactly the one
used to check the integer certificate in *How a System Forms* §19.
-/

namespace Distinctions.Formation

noncomputable section
namespace Uniformization

private def four (f : Fin 4 → ℝ) := (sites.map f).sum

private theorem four_nonneg {f : Fin 4 → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ four f := by
  simp only [four, sites, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact add_nonneg (h _) (add_nonneg (h _) (add_nonneg (h _) (h _)))

private theorem four_le {f : Fin 4 → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) :
    four f ≤ 4 * c := by
  simp only [four, sites, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linarith only [h 0, h 1, h 2, h 3]

private theorem four_sum (p : Fin 4 → Config → ℝ) (u : Config → ℝ) :
    ∑ y, four (fun i => p i y) * u y = four fun i => ∑ y, p i y * u y := by
  simp [four, sites, add_mul, Finset.sum_add_distrib]

private def point (x : Config) (w : ℝ) (y : Config) : ℝ := if y = x then w else 0

private theorem point_nonneg (x y : Config) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ point x w y := by unfold point; split <;> simp [hw]

private theorem point_sum (x : Config) (w : ℝ) (u : Config → ℝ) :
    ∑ y, point x w y * u y = w * u x := by
  simp [point, ite_mul]

/-- Total rate from `x` to `y`, multiplied by 1600. -/
def raw (x y : Config) : ℝ :=
  1600 * four (fun i => point (edit x i 0) (if atSite x i = 0 then 0 else 1) y) +
  four fun i => four fun j => four fun k =>
    point (edit x k 1) (birthWeight x i j k 1) y +
    point (edit x k 2) (birthWeight x i j k 2) y

private theorem weights (x : Config) (i j k : Fin 4) (v : Slot) :
    0 ≤ (birthWeight x i j k v : ℝ) ∧ (birthWeight x i j k v : ℝ) ≤ 486 := by
  simp only [birthWeight]
  split_ifs <;> norm_num

theorem raw_nonneg (x y : Config) : 0 ≤ raw x y := by
  refine add_nonneg (mul_nonneg (by norm_num) (four_nonneg fun i =>
    point_nonneg _ _ ?_)) (four_nonneg fun i => four_nonneg fun j =>
    four_nonneg fun k => add_nonneg (point_nonneg _ _ (weights _ _ _ _ _).1)
      (point_nonneg _ _ (weights _ _ _ _ _).1))
  split <;> norm_num

private theorem raw_apply (x : Config) (u : Config → ℝ) :
    ∑ y, raw x y * u y =
      1600 * four (fun i => (if atSite x i = 0 then 0 else 1) * u (edit x i 0)) +
      four fun i => four fun j => four fun k =>
        (birthWeight x i j k 1 : ℝ) * u (edit x k 1) +
        (birthWeight x i j k 2 : ℝ) * u (edit x k 2) := by
  simp only [raw, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    four_sum, point_sum]

theorem raw_mass_le (x : Config) : ∑ y, raw x y ≤ 80000 := by
  have h := raw_apply x (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have hd : four (fun i => if atSite x i = 0 then 0 else 1) ≤ 4 * 1 :=
    four_le (fun _ => by split <;> norm_num)
  have hb := four_le (fun i => four_le (fun j => four_le (fun k =>
    add_le_add (weights x i j k 1).2 (weights x i j k 2).2)))
  linarith only [hd, hb]

theorem raw_loss (x : Config) (u : Config → ℝ) :
    ∑ y, raw x y * (u x - u y) = realLoss u x := by
  rw [raw_apply x (fun y => u x - u y)]
  have hd (i : Fin 4) : (if atSite x i = 0 then (0 : ℝ) else 1) *
      (u x - u (edit x i 0)) = (if atSite x i = 0 then 0 else u x - u (edit x i 0)) := by
    split <;> simp
  simp only [hd]
  rfl

/-- One clock epoch. The unused rate is assigned to the diagonal. -/
def step (x y : Config) : ℝ :=
  if 2 ≤ active x then
    (raw x y + point x (80000 - ∑ z, raw x z) y) / 80000
  else point x 1 y

theorem step_nonneg (x y : Config) : 0 ≤ step x y := by
  unfold step
  split
  · exact div_nonneg (add_nonneg (raw_nonneg _ _)
      (point_nonneg _ _ (sub_nonneg.mpr (raw_mass_le _)))) (by norm_num)
  · exact point_nonneg _ _ zero_le_one

/-- Uniformization identity, in the same scaling as `realLoss`. -/
theorem step_apply (x : Config) (u : Config → ℝ) :
    ∑ y, step x y * u y =
      if 2 ≤ active x then u x - realLoss u x / 80000 else u x := by
  by_cases hx : 2 ≤ active x
  · have h := raw_loss x u
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
    simp only [step, if_pos hx, div_mul_eq_mul_div, ← Finset.sum_div,
      add_mul, Finset.sum_add_distrib, point_sum]
    rw [← h]
    ring
  · simp only [step, if_neg hx, point_sum, one_mul]

theorem step_mass (x : Config) : ∑ y, step x y = 1 := by
  have h := step_apply x (fun _ => 1)
  simpa [← raw_loss] using h

theorem absorbed (x : Config) (hx : active x ≤ 1) (u : Config → ℝ) :
    ∑ y, step x y * u y = u x := by
  rw [step_apply, if_neg (by omega)]

end Uniformization
end
end Distinctions.Formation
