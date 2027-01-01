module

public import Distinctions.Physics.Sharp
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-! # Finite cluster recoil, The Physics of a Record, §§22–23
We separate the path-length bound for a single cluster from the finite
probability and matrix arguments that produce the depth factor k.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum Real
open scoped ComplexOrder

theorem square_convex : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  linear_combination (a * x ^ 2 + b * y ^ 2) * hab + mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))

theorem arcsin_sq_convex : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => arcsin x ^ 2) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h0 := arcsin_nonneg.mpr hx.1
  have h1 := arcsin_nonneg.mpr hy.1
  have hu := arcsin_le_pi_div_two x
  have hv := arcsin_le_pi_div_two y
  have hx' : arcsin x ∈ Set.Icc 0 π := ⟨h0, by linarith [pi_pos]⟩
  have hy' : arcsin y ∈ Set.Icc 0 π := ⟨h1, by linarith [pi_pos]⟩
  have hc := strictConcaveOn_sin_Icc.concaveOn.2 hx' hy' ha hb hab
  rw [sin_arcsin (by linarith [hx.1]) hx.2, sin_arcsin (by linarith [hy.1]) hy.2] at hc
  have hm := convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 hx hy ha hb hab
  have ht := convex_Icc (𝕜 := ℝ) (-(π / 2)) (π / 2)
    (arcsin_mem_Icc x) (arcsin_mem_Icc y) ha hb hab
  have he := (arcsin_le_iff_le_sin ⟨by linarith [hm.1], hm.2⟩ ht).mpr hc
  exact (pow_le_pow_left₀ (arcsin_nonneg.mpr hm.1) he 2).trans
    (square_convex.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

variable {ι Ω C J : Type} [Fintype ι] [Fintype Ω] [Fintype C] [Fintype J]

def variance (ρ B : Op ι) := mean ρ (B * B) - mean ρ B ^ 2

theorem mean_sum_right (ρ : Op ι) (G : C → Op ι) :
    mean ρ (∑ c, G c) = ∑ c, mean ρ (G c) := by
  simp only [mean, Finset.mul_sum, trace_sum, Complex.re_sum]

theorem mean_mixture (w : Ω → ℝ) (σ : Ω → Op ι) (B : Op ι) :
    mean (∑ i, w i • σ i) B = ∑ i, w i * mean (σ i) B := by
  simp only [mean, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul,
    Complex.re_sum, Complex.smul_re, smul_eq_mul]

theorem variance_concave {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (σ : Ω → Op ι) (B : Op ι) :
    ∑ i, w i * variance (σ i) B ≤ variance (∑ i, w i • σ i) B := by
  simp only [variance, mean_mixture, mul_sub, Finset.sum_sub_distrib]
  apply sub_le_sub_left
  simpa only [smul_eq_mul] using square_convex.map_sum_le
    (t := Finset.univ) (p := fun i => mean (σ i) B) (fun i _ => hw i) hn (fun _ _ => Set.mem_univ _)

theorem variance_sum (ρ : Op ι) (G : C → Op ι)
    (h : ∀ i j, i ≠ j → mean ρ (G i * G j) = mean ρ (G i) * mean ρ (G j)) :
    variance ρ (∑ i, G i) = ∑ i, variance ρ (G i) := by
  classical
  simp only [variance, pow_two, mean_sum_right, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    exact sub_eq_zero.mpr (h j i hji)
  · simp

/-- One component. Cluster membership may be different in every component. -/
theorem cluster_cost [DecidableEq C] {k : ℕ} (g : J → C)
    (hk : ∀ c, (Finset.univ.filter fun j => g j = c).card ≤ k)
    {cost : J → ℝ} {budget : C → ℝ} (h0 : ∀ c, 0 ≤ budget c)
    (h : ∀ j, cost j ≤ budget (g j)) : ∑ j, cost j ≤ k * ∑ c, budget c := by
  rw [← Finset.sum_fiberwise Finset.univ g cost, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hle : ∀ j ∈ Finset.univ.filter (fun j => g j = c), cost j ≤ budget c := by
    intro j hj
    rw [← (Finset.mem_filter.mp hj).2]
    exact h j
  refine (Finset.sum_le_card_nsmul _ cost (budget c) hle).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk c) (h0 c)

/-- Passing to a common mixture can only decrease the squared-angle cost.
The observable R denotes the signed response pulled back to the initial
state (the half-difference of the two tested observables). -/
theorem mixture_angle {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    {σ : Ω → Op ι} {R : Op ι} {D : Ω → ℝ} {ε : ℝ}
    (hb : 1 - 2 * ε ≤ mean (∑ i, w i • σ i) R) (he : ε ≤ 1 / 2)
    (hD : ∀ i, D i ∈ Set.Icc (0 : ℝ) 1) (hR : ∀ i, mean (σ i) R ≤ D i) :
    arcsin (1 - 2 * ε) ^ 2 ≤ ∑ i, w i * arcsin (D i) ^ 2 := by
  rw [mean_mixture] at hb
  have hu : 1 - 2 * ε ≤ ∑ i, w i * D i :=
    hb.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hR i) (hw i))
  apply le_trans (pow_le_pow_left₀ (arcsin_nonneg.mpr (by linarith : 0 ≤ 1 - 2 * ε))
    (arcsin_le_arcsin hu) 2)
  simpa only [smul_eq_mul] using arcsin_sq_convex.map_sum_le
    (t := Finset.univ) (p := D) (fun i _ => hw i) hn (fun i _ => hD i)

theorem speed_cost {x D hbar d : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D)
    (hh : 0 < hbar) (hd : 0 < d) (hs : arcsin D ≤ d * Real.sqrt x / hbar) :
    hbar ^ 2 / d ^ 2 * arcsin D ^ 2 ≤ x := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < d ^ 2), mul_comm (hbar ^ 2),
    ← mul_pow]
  have h := pow_le_pow_left₀ (mul_nonneg (arcsin_nonneg.mpr hD) hh.le) ((le_div_iff₀ hh).mp hs) 2
  rwa [mul_pow d, Real.sq_sqrt hx, mul_comm (d ^ 2)] at h

/-- Theorem 8 for finite mixtures and finite Hermitian generators.
G i c is the total generator in cluster c of component i. Independence
across clusters is used only via factorization of the cross moments.
The explicit physical inputs are the speed limit, local response bounds
and the identification of the added variance with the reader variance. -/
theorem finite_recoil [DecidableEq C] {w : Ω → ℝ} {σ : Ω → Op ι}
    {G : Ω → C → Op ι} {B : Op ι} {g : Ω → J → C} {R : J → Op ι}
    {D : Ω → J → ℝ} {ε : J → ℝ} {k : ℕ} {hbar d Δ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hσ : ∀ i, Density (σ i))
    (hG : ∀ i c, (G i c).IsHermitian) (hsum : ∀ i, ∑ c, G i c = B)
    (hcross : ∀ i c c', c ≠ c' → mean (σ i) (G i c * G i c') =
      mean (σ i) (G i c) * mean (σ i) (G i c'))
    (hk : 0 < k) (hdepth : ∀ i c, (Finset.univ.filter fun j => g i j = c).card ≤ k)
    (hh : 0 < hbar) (hd : 0 < d) (he : ∀ j, ε j ≤ 1 / 2)
    (hb : ∀ j, 1 - 2 * ε j ≤ mean (∑ i, w i • σ i) (R j))
    (hD : ∀ i j, D i j ∈ Set.Icc (0 : ℝ) 1) (hR : ∀ i j, mean (σ i) (R j) ≤ D i j)
    (hspeed : ∀ i j, arcsin (D i j) ≤ d * Real.sqrt (variance (σ i) (G i (g i j))) / hbar)
    (hkick : Δ = variance (∑ i, w i • σ i) B) :
    hbar ^ 2 / (k * d ^ 2) * ∑ j, arcsin (1 - 2 * ε j) ^ 2 ≤ Δ := by
  classical
  let r := hbar ^ 2 / d ^ 2
  have hv (i : Ω) (c : C) : 0 ≤ variance (σ i) (G i c) :=
    sub_nonneg.mpr (mean_sq_le (hσ i) (hG i c))
  have hi (i : Ω) : r * ∑ j, arcsin (D i j) ^ 2 ≤ k * variance (σ i) B := by
    rw [Finset.mul_sum, ← hsum i, variance_sum _ _ (hcross i)]
    exact cluster_cost (g i) (hdepth i) (hv i) fun j =>
      speed_cost (hv i _) (hD i j).1 hh hd (hspeed i j)
  have hj (j : J) := mixture_angle hw hn (hb j) (he j)
    (D := fun i => D i j) (fun i => hD i j) (fun i => hR i j)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have heq : hbar ^ 2 / (k * d ^ 2) = r / k := by unfold r; field_simp; ring
  rw [hkick, heq, div_mul_eq_mul_div, div_le_iff₀ hk']
  calc
    _ ≤ r * ∑ j, ∑ i, w i * arcsin (D i j) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj j) (by unfold r; positivity)
    _ = ∑ i, w i * (r * ∑ j, arcsin (D i j) ^ 2) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ ∑ i, w i * (k * variance (σ i) B) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (hw i)
    _ = k * ∑ i, w i * variance (σ i) B := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ _ := by
      rw [mul_comm _ (k : ℝ)]
      exact mul_le_mul_of_nonneg_left (variance_concave hw hn σ B) hk'.le

end Distinctions.Physics
