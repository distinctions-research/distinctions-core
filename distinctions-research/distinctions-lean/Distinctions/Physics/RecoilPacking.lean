module

public import Distinctions.Physics.RecoilDynamics

@[expose] public section

/-! # Integer cluster count and errors near zero

A refinement of the finite recoil inequality. At least n clusters are occupied
if (n − 1) k < R. Even if the partition depends on a hidden mixture label,
the total error controls the loss of distinguishability on n occupied clusters.
For perfect records this gives a factor ⌈R/k⌉ in place of R/k.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum Real
open scoped ComplexOrder Kronecker

variable {ι Ω C J : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype C]
  [DecidableEq C] [Fintype J]

/-- A conservative lower bound on average absolute response across n occupied clusters. -/
def packedBias (n : ℕ) (D : J → ℝ) := max 0 (1 - (∑ j, (1 - D j)) / n)

theorem packedBias_mem (n : ℕ) {D : J → ℝ} (hD : ∀ j, D j ∈ Set.Icc (0 : ℝ) 1) :
    packedBias n D ∈ Set.Icc (0 : ℝ) 1 := by
  have hu : 0 ≤ ∑ j, (1 - D j) := Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hD j).2
  exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩

/-- Select n occupied clusters and apply Jensen to their responses.
The total response deficit over the selection is bounded by the deficit
over all readers. The labels and the selection are local to one component. -/
theorem packed_component {k n : ℕ} (hn : 0 < n) (g : J → C)
    (hcard : (n - 1) * k < Fintype.card J)
    (hdepth : ∀ c, (Finset.univ.filter fun j => g j = c).card ≤ k)
    {D : J → ℝ} (hD : ∀ j, D j ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) {v : C → ℝ} (hv : ∀ c, 0 ≤ v c)
    (hbudget : ∀ j, r * arcsin (D j) ^ 2 ≤ v (g j)) :
    r * n * arcsin (packedBias n D) ^ 2 ≤ ∑ c, v c := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : n ≤ (Finset.univ.image g).card := by
    have hc : Fintype.card J ≤ (Finset.univ.image g).card * k := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_image g Finset.univ]
      exact (Finset.sum_le_card_nsmul _ _ k (fun c _ => hdepth c)).trans_eq (smul_eq_mul _ _)
    by_contra! h
    have hb := Nat.mul_le_mul_right k (show (Finset.univ.image g).card ≤ n - 1 by omega)
    omega
  obtain ⟨S, hS, hsize⟩ := Finset.exists_subset_card_eq hs
  let loss (c : C) := ∑ j ∈ Finset.univ.filter (fun j => g j = c), (1 - D j)
  have hl (c : C) : 0 ≤ loss c := Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hD j).2
  have hsub : ∑ c ∈ S, loss c ≤ ∑ j, (1 - D j) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun c _ _ => hl c)).trans_eq ?_
    exact Finset.sum_fiberwise Finset.univ g (fun j => 1 - D j)
  let p (c : C) := max 0 (1 - loss c)
  have hp (c : C) : p c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (hl c))⟩
  have havg : packedBias n D ≤ (∑ c ∈ S, p c) / n := by
    refine max_le (div_nonneg (Finset.sum_nonneg fun c _ => (hp c).1) hn'.le) ?_
    have hmin : ∑ c ∈ S, (1 - loss c) ≤ ∑ c ∈ S, p c :=
      Finset.sum_le_sum fun _ _ => le_max_right _ _
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsize, mul_one] at hmin
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne', one_mul]
    exact (sub_le_sub_left hsub _).trans hmin
  have hw : ∑ _c ∈ S, (1 : ℝ) / n = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, hsize]
    field_simp
  have hj := arcsin_sq_convex.map_sum_le (p := p) (fun _ _ => by positivity) hw
    (fun c _ => hp c)
  simp only [smul_eq_mul, one_div_mul_eq_div, ← Finset.sum_div] at hj
  have ht := (pow_le_pow_left₀ (arcsin_nonneg.mpr (packedBias_mem n hD).1)
    (arcsin_le_arcsin havg) 2).trans hj
  rw [mul_assoc, mul_comm (n : ℝ)]
  refine (mul_le_mul_of_nonneg_left ((le_div_iff₀ hn').mp ht) hr).trans ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun c _ _ => hv c))
  refine Finset.sum_le_sum fun c hc => ?_
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hS hc)
  have hloss : 1 - D j ≤ loss (g j) :=
    Finset.single_le_sum (f := fun l => 1 - D l) (fun l _ => sub_nonneg.mpr (hD l).2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)
  have hle : p (g j) ≤ D j := max_le (hD j).1 (by linarith only [hloss])
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (arcsin_nonneg.mpr (hp _).1)
    (arcsin_le_arcsin hle) 2) hr).trans (hbudget j)


/-- Jensen across mixture components after the selection. The observable
bounds are for the mixture as a whole, with no pointwise error requirement
for a component of small probability. -/
theorem packed_mixture {w : Ω → ℝ} {D : Ω → J → ℝ} {ε : J → ℝ}
    {n : ℕ} {q : ℝ} (hn : 0 < n)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hD : ∀ i j, D i j ∈ Set.Icc (0 : ℝ) 1)
    (hresp : ∀ j, 1 - 2 * ε j ≤ ∑ i, w i * D i j)
    (hq : 0 ≤ q) (htotal : 2 * ∑ j, ε j ≤ n * (1 - q)) :
    arcsin q ^ 2 ≤ ∑ i, w i * arcsin (packedBias n (D i)) ^ 2 := by
  let p i := packedBias n (D i)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmiss (j : J) : ∑ i, w i * (1 - D i j) ≤ 2 * ε j := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ht, ← Finset.sum_mul, one_mul]
    linarith only [hresp j]
  have hcomp (i : Ω) : n * (1 - p i) ≤ ∑ j, (1 - D i j) := by
    rw [mul_comm, ← le_div_iff₀ hn']
    exact sub_le_comm.mp (le_max_right _ _)
  have hsum : (n : ℝ) * (1 - ∑ i, w i * p i) ≤ n * (1 - q) := by
    calc
      _ = ∑ i, w i * (n * (1 - p i)) := by
        simp only [mul_left_comm (w _) (n : ℝ), ← Finset.mul_sum, mul_sub, mul_one,
          Finset.sum_sub_distrib, ht, ← Finset.sum_mul, one_mul]
      _ ≤ ∑ i, w i * (∑ j, (1 - D i j)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcomp i) (hw i)
      _ = ∑ j, ∑ i, w i * (1 - D i j) := by simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ j, 2 * ε j := Finset.sum_le_sum fun j _ => hmiss j
      _ ≤ _ := by rw [← Finset.mul_sum]; exact htotal
  have hq' : q ≤ ∑ i, w i * p i := (sub_le_sub_iff_left _).mp (le_of_mul_le_mul_left hsum hn')
  refine (pow_le_pow_left₀ (arcsin_nonneg.mpr hq) (arcsin_le_arcsin hq') 2).trans ?_
  simpa only [smul_eq_mul, p] using arcsin_sq_convex.map_sum_le
    (t := Finset.univ) (p := p) (fun i _ => hw i) ht (fun i _ => packedBias_mem n (hD i))


/-- Finite recoil with at least n occupied clusters. For perfect readers
take q = 1. With errors, take q = 1 − 2 (∑ εⱼ) / n when this is nonnegative.
The bound complements the sum of individual costs in `cluster_recoil`. -/
theorem packed_recoil {w : Ω → ℝ} {σ : Ω → Op ι} {ρ : Op ι}
    {G : Ω → C → Op ι} {B : Op ι} {g : Ω → J → C} {A : J → Op ι}
    {ε : J → ℝ} {k n : ℕ} {hbar d s q : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hσ : ∀ i, Density (σ i))
    (hmix : ρ = ∑ i, w i • σ i)
    (hG : ∀ i c, (G i c).IsHermitian) (hsum : ∀ i, ∑ c, G i c = B)
    (hcomm : ∀ i c c', c ≠ c' → Commute (G i c) (G i c'))
    (hcross : ∀ i c c', c ≠ c' → mean (σ i) (G i c * G i c') =
      mean (σ i) (G i c) * mean (σ i) (G i c'))
    (ha : ∀ j, Binary (A j)) (hloc : ∀ i j c, c ≠ g i j → Commute (G i c) (A j))
    (hdepth : ∀ i c, (Finset.univ.filter fun j => g i j = c).card ≤ k)
    (hh : 0 < hbar) (hd : 0 < d)
    (herr : ∀ j, decisionError (evolveState B s ρ) (evolveState B (s + d / hbar) ρ) (A j) ≤ ε j)
    (hn : 0 < n) (hcard : (n - 1) * k < Fintype.card J)
    (hq : 0 ≤ q) (htotal : 2 * ∑ j, ε j ≤ n * (1 - q)) :
    hbar ^ 2 / d ^ 2 * n * arcsin q ^ 2 ≤ variance ρ B := by
  let R := fun j => response B (A j) s (s + d / hbar)
  let D := fun i j => |mean (σ i) (R j)|
  let r := hbar ^ 2 / d ^ 2
  have hr : 0 ≤ r := by unfold r; positivity
  have hD (i : Ω) (j : J) : D i j ∈ Set.Icc (0 : ℝ) 1 := by
    have hb : B.IsHermitian := by
      rw [← hsum i]
      exact hermitian_finset_sum _ (hG i)
    exact response_range (hσ i) hb (ha j) _ _
  have hb (j : J) : 1 - 2 * ε j ≤ ∑ i, w i * D i j := by
    have hu : 1 - 2 * ε j ≤ mean ρ (R j) := by
      unfold R
      rw [← error_formula]
      linarith only [herr j]
    rw [hmix, mean_mixture] at hu
    exact hu.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hw i))
  have hv (i : Ω) (c : C) : 0 ≤ variance (σ i) (G i c) :=
    sub_nonneg.mpr (mean_sq_le (hσ i) (hG i c))
  have hi (i : Ω) : r * n * arcsin (packedBias n (D i)) ^ 2 ≤ variance (σ i) B := by
    rw [← hsum i, variance_sum _ _ (hcross i)]
    refine packed_component hn (g i) hcard (hdepth i) (hD i) hr (hv i) fun j => ?_
    have h := local_speed_limit (hσ i) (ha j) (hG i) (fun l => hcomm i l (g i j))
      (hloc i j) s (s + d / hbar)
    rw [hsum i, add_sub_cancel_left, abs_of_pos (div_pos hd hh), div_mul_eq_mul_div] at h
    exact speed_cost (hv i _) (hD i j).1 hh hd h
  have hm := packed_mixture hn hw ht hD hb hq htotal
  refine (mul_le_mul_of_nonneg_left hm (show 0 ≤ r * n by positivity)).trans ?_
  rw [hmix, Finset.mul_sum]
  refine le_trans ?_ (variance_concave hw ht σ B)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hi i) (hw i)


/-- Numerical illustration at the variance scale of §24. In the finite
cluster model 100 perfect readers with this budget need depth at least 17.
The argument rules out seven occupied clusters. It does not discretize
the continuous pointer state of that section. -/
theorem hundred_record_depth {w : Ω → ℝ} {σ : Ω → Op ι} {ρ : Op ι}
    {G : Ω → C → Op ι} {B : Op ι} {g : Ω → J → C} {A : J → Op ι}
    {k : ℕ} {hbar d s : ℝ}
    (hcount : Fintype.card J = 100)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hσ : ∀ i, Density (σ i))
    (hmix : ρ = ∑ i, w i • σ i)
    (hG : ∀ i c, (G i c).IsHermitian) (hsum : ∀ i, ∑ c, G i c = B)
    (hcomm : ∀ i c c', c ≠ c' → Commute (G i c) (G i c'))
    (hcross : ∀ i c c', c ≠ c' → mean (σ i) (G i c * G i c') =
      mean (σ i) (G i c) * mean (σ i) (G i c'))
    (ha : ∀ j, Binary (A j)) (hloc : ∀ i j c, c ≠ g i j → Commute (G i c) (A j))
    (hdepth : ∀ i c, (Finset.univ.filter fun j => g i j = c).card ≤ k)
    (hh : 0 < hbar) (hd : 0 < d)
    (herr : ∀ j, decisionError (evolveState B s ρ) (evolveState B (s + d / hbar) ρ) (A j) = 0)
    (hbudget : variance ρ B ≤ hbar ^ 2 / d ^ 2 * (25 * π ^ 2 / 16)) :
    17 ≤ k := by
  by_contra! h
  have hcard : (7 - 1) * k < Fintype.card J := by omega
  have hcost := packed_recoil (ε := fun _ => 0) (q := 1) hw ht hσ hmix hG hsum hcomm
    hcross ha hloc hdepth hh hd (fun j => (herr j).le) (by norm_num) hcard zero_le_one (by simp)
  norm_num [arcsin_one] at hcost
  have hp : 0 < hbar ^ 2 / d ^ 2 * π ^ 2 := by positivity
  linarith only [hp, hcost, hbudget]

end Distinctions.Physics
