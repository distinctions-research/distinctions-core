module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Entropy budgets for a mixed source

Write c for log d, g for the initial helper entropy rate, and e for
the rate of the ideal private output together with the helper.
The lower bound on entropy gain and the typical projection ranks are
inputs. These lemmas separate the finite counting and limiting steps
from any physical realization of a reader.
-/

noncomputable section
namespace Distinctions.Observer.MixedSource

open Finset Filter Real Topology

variable {c g e a j ε δ t : ℝ}

/-- Rate for the private output on a prefix and the untouched helper
on the suffix. -/
def profile (g e t : ℝ) : ℝ := t * e + (1-t) * g

/-- If a positive fraction is left unused, the saving on just that
suffix bounds the available room at every checkpoint. -/
theorem saving (hg : g ≤ c) (he : e ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1-ε) :
    profile g e t ≤ c - ε * (c-g) := by
  unfold profile
  nlinarith only [mul_nonneg ht (sub_nonneg.mpr he),
    mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hg)]

/-- The grid depends only on the rates and the unused fraction. Its
spacing budgets two log d per extra visit, even if all children branch.
One margin remains for typicality and another for disjoint age spaces. -/
theorem grid (hc : 0 < c) (hg : g < c) (he : e ≤ c) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ (m : ℕ) (δ : ℝ) (u : ℕ → ℝ), 0 < m ∧ 0 < δ ∧ u 0 = 0 ∧ u m = 1-ε ∧
      ∀ i < m, 0 ≤ u i ∧ u i ≤ u (i+1) ∧
        profile g e (u i) + δ + 2*c*(u (i+1)-u i) ≤ c-δ := by
  let δ := ε * (c-g) / 3
  have hδ : 0 < δ := div_pos (mul_pos hε (sub_pos.mpr hg)) (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*c/δ)
  have hp : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hm' : 2*c < (m:ℝ)*δ := (div_lt_iff₀ hδ).mp hm
  let u (i : ℕ) := (i:ℝ) * ((1-ε)/m)
  have hn : 0 ≤ (1-ε)/(m:ℝ) := div_nonneg (sub_nonneg.mpr hε') hp.le
  have hlast : u m = 1-ε := mul_div_cancel₀ _ hp.ne'
  refine ⟨m,δ,u,Nat.cast_pos.mp hp,hδ,by simp [u],hlast,?_⟩
  intro i hi
  have h0 : 0 ≤ u i := mul_nonneg (Nat.cast_nonneg _) hn
  have hu : u (i+1)-u i = (1-ε)/m := by simp only [u,Nat.cast_add,Nat.cast_one]; ring
  have ht : u i ≤ 1-ε :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hn).trans_eq hlast
  have hw : 2*c*((1-ε)/m) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith
  refine ⟨h0,sub_nonneg.mp (hu.symm ▸ hn),?_⟩
  rw [hu]
  have hv : ε * (c-g) = 3 * δ := by unfold δ; ring
  linarith only [hw, hv, saving hg.le he h0 ht]

/-- A linear number of age labels fits into any fixed rate margin. -/
theorem room (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) + 1 ≤ exp (n*δ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4/δ^2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have he : 4 ≤ (n:ℝ)*δ^2 := by
    rw [← div_le_iff₀ (by positivity)]
    exact hN.le.trans (Nat.cast_le.mpr hn)
  let x := (n:ℝ)*δ/2
  have hx : 0 ≤ x := by unfold x; positivity
  have hs : (n:ℝ) ≤ x^2 := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]
  calc
    _ ≤ (x+1)^2 := by nlinarith
    _ ≤ (exp x)^2 := pow_le_pow_left₀ (by linarith) (add_one_le_exp x) 2
    _ = _ := by rw [sq, ← exp_add, show x+x = n*δ by unfold x; ring]

/-- Physical dimensions are integer counts. A single exponential margin
handles all age spaces, including the initial one. -/
theorem pack {d : ℕ} (hd : 0 < d) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : Fin (n+1) → ℕ,
      (∀ i, (r i : ℝ) ≤ exp (n*(log d-δ))) → (∑ i, r i) ≤ d^n := by
  filter_upwards [room hδ] with n hn
  intro r hr
  have hsum := sum_le_sum (s := univ) fun i _ => hr i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  have hk := hsum.trans (mul_le_mul_of_nonneg_right hn (exp_pos _).le)
  rw [← exp_add, show (n:ℝ)*δ+n*(log d-δ) = n*log d by ring, exp_nat_mul,
    exp_log (by positivity)] at hk
  exact_mod_cast hk


/-- Typical ranks multiplied by the full intervening branch count fit
simultaneously. The rank hypothesis may include rounding errors in δ. -/
theorem grid_packing {d : ℕ} (hd : 1 < d) (hg : g < log d) (he : e ≤ log d)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ (m : ℕ) (δ : ℝ) (u : ℕ → ℝ), 0 < m ∧ 0 < δ ∧ u 0 = 0 ∧ u m = 1-ε ∧
      (∀ i < m, u i ≤ u (i+1)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ r : Fin (n+1) → ℕ,
        (∀ i, ∃ k < m, (r i : ℝ) ≤ exp (n*(profile g e (u k) + δ)) *
          exp (n*(2*log d*(u (k+1)-u k)))) → (∑ i, r i) ≤ d^n := by
  obtain ⟨m,δ,u,hm,hδ,h0,h1,hw⟩ := grid (log_pos (by exact_mod_cast hd)) hg he hε hε'
  refine ⟨m,δ,u,hm,hδ,h0,h1,fun i hi => (hw i hi).2.1,?_⟩
  filter_upwards [pack (zero_lt_one.trans hd) hδ] with n hn
  intro r hr
  apply hn
  intro i
  obtain ⟨k,hk,hi⟩ := hr i
  rw [← exp_add, ← mul_add] at hi
  exact hi.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (hw k hk).2.2 (Nat.cast_nonneg _)))

/-- The public comparison for length n bounds the private entropy by
n times capacity plus a vanishing per-letter allowance. -/
theorem necessary {privateEntropy overhead : ℕ → ℝ}
    (hl : ∀ n : ℕ, 0 < n → n * e ≤ privateEntropy n)
    (hu : ∀ᶠ n in atTop, privateEntropy n ≤ n * (c + overhead n))
    (ho : Tendsto overhead atTop (𝓝 0)) : e ≤ c := by
  by_contra! h
  obtain ⟨n,h₁,h₂,h₃⟩ := ((eventually_gt_atTop 0).and (hu.and
    (ho.eventually (gt_mem_nhds (sub_pos.mpr h))))).exists
  have he := le_of_mul_le_mul_left ((hl n h₁).trans h₂) (Nat.cast_pos.mpr h₁)
  change overhead n < e-c at h₃
  linarith

/-- At full helper rate the entropy gain comparison squeezes the joint
rate j to zero. The entropy triangle then forces the arrival rate a to
equal capacity. The positive coefficient k is the weight of depolarization. -/
theorem saturation {k : ℝ} (hk : 0 < k) (hg : g = c) (he : e ≤ c)
    (ha : a ≤ c) (hj : 0 ≤ j) (htri : g ≤ a+j)
    (hgain : g + k*(c+j-g) ≤ e) :
    j = 0 ∧ a = c ∧ e = c := by
  have hle : k*j ≤ 0 := by rw [hg] at hgain; linarith
  have heq : j = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hk) hj
  rw [heq] at htri hgain
  simp only [hg, add_zero, sub_self, mul_zero] at hgain
  exact ⟨heq,by linarith,he.antisymm hgain⟩

/-- For a stationary margin, the entropy rate bounds each block's entropy
per letter from below. Equality in the dimension bound certifies a tracial
block. Neither assumption concerns independence of the two margins. -/
structure Margin (c s : ℝ) (tracial : ℕ → Prop) where
  entropy : ℕ → ℝ
  floor : ∀ n, n * s ≤ entropy n
  ceiling : ∀ n, entropy n ≤ n * c
  equality : ∀ n, entropy n = n * c → tracial n

theorem Margin.full {T : ℕ → Prop} (M : Margin c g T) (hg : g = c) : ∀ n, T n := by
  intro n
  apply M.equality
  subst g
  exact le_antisymm (M.ceiling n) (M.floor n)

/-- Both margins are tracial at every block size, despite the freedom
to correlate the two streams. Joint entropy can still be sublinear. -/
theorem full_blocks {k : ℝ} {TG TA : ℕ → Prop}
    (G : Margin c g TG) (A : Margin c a TA) (hk : 0 < k)
    (hg : g = c) (he : e ≤ c) (hj : 0 ≤ j) (htri : g ≤ a+j)
    (hgain : g + k*(c+j-g) ≤ e) :
    j = 0 ∧ e = c ∧ (∀ n, TG n) ∧ (∀ n, TA n) := by
  have ha : a ≤ c := by simpa using (A.floor 1).trans (A.ceiling 1)
  obtain ⟨hz,ha',he'⟩ := saturation hk hg he ha hj htri hgain
  exact ⟨hz,he',G.full hg,A.full ha'⟩

/-- A different legal grid may witness each tolerance. If x is the
best attainable mean error at each size, any fixed grid gives an upper
bound on x. The vanishing remainders need not be uniform in the grid. -/
theorem vanishing {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ r : ℕ → ℝ,
      Tendsto r atTop (𝓝 0) ∧ ∀ᶠ n in atTop, x n ≤ ε + r n) :
    Tendsto x atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le (hx n)
  intro b hb
  let ε := min (b/2) 1
  have he : 0 < ε := lt_min (by linarith) zero_lt_one
  have he' : ε < b := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨r,hr,hu⟩ := h ε he (min_le_right _ _)
  filter_upwards [hu, hr.eventually (gt_mem_nhds (sub_pos.mpr he'))] with n hn hlt
  change r n < b-ε at hlt
  linarith

end Distinctions.Observer.MixedSource
