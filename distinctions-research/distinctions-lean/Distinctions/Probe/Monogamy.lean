module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# One Local Probe, §23. Monogamy from three local markers

Each joint remote outcome contributes a positive three-by-three real
moment matrix on the empty marker and Alice's two settings. Only one
off-diagonal entry needs to agree after summation across contexts.
The proof adds two quadratic forms with opposite coefficients on that
entry. All remote readouts can include a private randomized decoding.

The hypotheses involve separate classical outcome sets for the two
crossed contexts. They impose no relation between unmeasured remote
outcomes and require no Bob–Charlie operator algebra.
-/

noncomputable section
namespace Distinctions.Probe

/-- The quadratic form on the three markers, with coefficients (−t,u,v). -/
def markerForm (p m n k t u v : ℝ) : ℝ :=
  (t ^ 2 + u ^ 2 + v ^ 2) * p - 2 * t * (u * m + v * n) + 2 * u * v * k

/-- One joint remote setting. The entries are unnormalized, so outcomes
of zero mass cause no division. The signed mass m x w is the difference
of Alice's two joint probabilities at outcome w. -/
structure Remote (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  m : Fin 2 → Ω → ℝ
  k : Ω → ℝ
  normalized : ∑ w, mass w = 1
  positive : ∀ w t u v, 0 ≤ markerForm (mass w) (m 0 w) (m 1 w) (k w) t u v

/-- Signed expectation of a binary output conditional on the record. -/
def Signed {Ω : Type} (b : Ω → ℝ) := ∀ w, |b w| ≤ 1

theorem Signed.neg {Ω : Type} {b : Ω → ℝ} (h : Signed b) : Signed (fun w => -b w) :=
  fun w => by rw [abs_neg]; exact h w

/-- The CHSH convention with the minus sign at (1,1). -/
def bellScore (M : Fin 2 → Fin 2 → ℝ) : ℝ := M 0 0 + M 1 0 + (M 0 1 - M 1 1)

namespace Remote

variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (S : Remote Ω) (T : Remote Λ)

def overlap : ℝ := ∑ w, S.k w

def corr (b : Ω → ℝ) (x : Fin 2) : ℝ := ∑ w, b w * S.m x w

@[simp] theorem corr_neg (b : Ω → ℝ) (x : Fin 2) :
    S.corr (fun w => -b w) x = -S.corr b x := by
  simp [corr]

/-- The first context supplies Bob's setting zero and the second supplies one. -/
def score (b₀ : Ω → ℝ) (b₁ : Λ → ℝ) :=
  S.corr b₀ 0 + S.corr b₀ 1 + (T.corr b₁ 0 - T.corr b₁ 1)

theorem mass_nonneg (w : Ω) : 0 ≤ S.mass w := by
  simpa [markerForm] using S.positive w 1 0 0

theorem abs_m_le (x : Fin 2) (w : Ω) : |S.m x w| ≤ S.mass w := by
  have hp := S.positive w 1 1 0
  have hm := S.positive w 1 (-1) 0
  have hp' := S.positive w 1 0 1
  have hm' := S.positive w 1 0 (-1)
  simp only [markerForm] at *
  fin_cases x <;> rw [abs_le] <;> constructor <;> norm_num <;> linarith

theorem abs_corr_le {b : Ω → ℝ} (hb : Signed b) (x : Fin 2) : |S.corr b x| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← S.normalized]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb w)).trans (S.abs_m_le x w)

/-- The terms added for nonsaturated signs are the nonnegative squared
lengths of the sum and difference of Alice's two marker vectors. -/
private theorem pointwise (w : Ω) {b c : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) (t x y : ℝ) :
    2 * t * (x * (b * S.m 0 w + b * S.m 1 w) + y * (c * S.m 0 w - c * S.m 1 w)) ≤
      (t ^ 2 + 2 * x ^ 2 + 2 * y ^ 2) * S.mass w + 2 * (x ^ 2 - y ^ 2) * S.k w := by
  have hb' : 0 ≤ x ^ 2 * (1 - b ^ 2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by nlinarith [sq_abs b, abs_nonneg b]))
  have hc' : 0 ≤ y ^ 2 * (1 - c ^ 2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by nlinarith [sq_abs c, abs_nonneg c]))
  have h₀ := S.positive w t (x*b + y*c) (x*b - y*c)
  have h₁ := mul_nonneg hb' (S.positive w 0 1 1)
  have h₂ := mul_nonneg hc' (S.positive w 0 1 (-1))
  unfold markerForm at h₀ h₁ h₂
  linear_combination h₀ + h₁ + h₂

theorem weighted {b c : Ω → ℝ} (hb : Signed b) (hc : Signed c) (t x y : ℝ) :
    2 * t * (x * (S.corr b 0 + S.corr b 1) + y * (S.corr c 0 - S.corr c 1)) ≤
      t ^ 2 + 2 * x ^ 2 + 2 * y ^ 2 + 2 * (x ^ 2 - y ^ 2) * S.overlap := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun w _ => S.pointwise w (hb w) (hc w) t x y
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, S.normalized,
    mul_one] at hs
  exact hs

/-- A dual quadratic bound, with no use of the two uncrossed contexts. -/
theorem crossed_bound (hk : S.overlap = T.overlap) {b₀ c₁ : Ω → ℝ} {b₁ c₀ : Λ → ℝ}
    (hb₀ : Signed b₀) (hb₁ : Signed b₁) (hc₀ : Signed c₀) (hc₁ : Signed c₁)
    (t x y : ℝ) :
    2 * t * (x * S.score T b₀ b₁ + y * T.score S c₀ c₁) ≤
      2 * t ^ 2 + 4 * (x ^ 2 + y ^ 2) := by
  have hs := S.weighted hb₀ hc₁ t x y
  have ht := T.weighted hc₀ hb₁ t y x
  rw [hk] at hs
  unfold score
  linear_combination hs + ht

theorem crossed_monogamy (hk : S.overlap = T.overlap) {b₀ c₁ : Ω → ℝ} {b₁ c₀ : Λ → ℝ}
    (hb₀ : Signed b₀) (hb₁ : Signed b₁) (hc₀ : Signed c₀) (hc₁ : Signed c₁) :
    S.score T b₀ b₁ ^ 2 + T.score S c₀ c₁ ^ 2 ≤ 8 := by
  let x := S.score T b₀ b₁
  let y := T.score S c₀ c₁
  let r := x ^ 2 + y ^ 2
  have h := S.crossed_bound T hk hb₀ hb₁ hc₀ hc₁ (r / 2) x y
  change 2 * (r / 2) * (x * x + y * y) ≤ 2 * (r / 2) ^ 2 + 4 * r at h
  rw [← sq, ← sq] at h
  change 2 * (r / 2) * r ≤ 2 * (r / 2) ^ 2 + 4 * r at h
  change r ≤ 8
  by_contra! hgt
  have hp : 0 < r := lt_trans (by norm_num : (0 : ℝ) < 8) hgt
  have hneg : r * (r - 8) ≤ 0 := by linear_combination 2 * h
  exact (not_lt_of_ge hneg) (mul_pos hp (sub_pos.mpr hgt))



/-- A fixed guess is read with the same sign twice for target 0,
and with opposite signs for target 1. The guess may be randomized. -/
theorem record_monogamy (hk : S.overlap = T.overlap) {b₀ g₀ : Ω → ℝ} {b₁ g₁ : Λ → ℝ}
    (hb₀ : Signed b₀) (hb₁ : Signed b₁) (hg₀ : Signed g₀) (hg₁ : Signed g₁)
    (hm : ∀ i, S.corr g₀ i = T.corr g₁ i) (x : Fin 2) :
    S.score T b₀ b₁ ^ 2 + (2 * S.corr g₀ x) ^ 2 ≤ 8 := by
  fin_cases x
  · have h := S.crossed_monogamy T hk hb₀ hb₁ hg₁ hg₀
    have he : T.score S g₁ g₀ = 2 * S.corr g₀ 0 := by
      rw [score, ← hm, ← hm]
      ring
    rw [he] at h
    exact h
  · have h := S.crossed_monogamy T hk hb₀ hb₁ hg₁ hg₀.neg
    have he : T.score S g₁ (fun w => -g₀ w) = 2 * S.corr g₀ 1 := by
      rw [score, corr_neg, corr_neg, ← hm, ← hm]
      ring
    rw [he] at h
    exact h

end Remote

variable {Ω : Type} [Fintype Ω]

/-- Two choices at Bob and two at Charlie. Within each joint setting
the two signed readouts are functions of the same remote outcome.
The equalities for AB and AC are exactly the pair correlations needed
from the marginal conditions. -/
structure Joint (Ω : Type) [Fintype Ω] where
  data : Fin 2 → Fin 2 → Remote Ω
  bob : Fin 2 → Fin 2 → Ω → ℝ
  charlie : Fin 2 → Fin 2 → Ω → ℝ
  hb : ∀ y z, Signed (bob y z)
  hc : ∀ y z, Signed (charlie y z)
  common : ∀ y z y' z', (data y z).overlap = (data y' z').overlap
  AB : Fin 2 → Fin 2 → ℝ
  AC : Fin 2 → Fin 2 → ℝ
  marginalB : ∀ x y z, (data y z).corr (bob y z) x = AB x y
  marginalC : ∀ x y z, (data y z).corr (charlie y z) x = AC x z

/-- Theorem 3 of One Local Probe. -/
theorem monogamy (P : Joint Ω) : bellScore P.AB ^ 2 + bellScore P.AC ^ 2 ≤ 8 := by
  have h := (P.data 0 1).crossed_monogamy (P.data 1 0) (P.common 0 1 1 0)
    (P.hb 0 1) (P.hb 1 0) (P.hc 1 0) (P.hc 0 1)
  simpa only [Remote.score, P.marginalB, P.marginalC, bellScore] using h

theorem monogamy_weighted (P : Joint Ω) (x y : ℝ) :
    |x * bellScore P.AB + y * bellScore P.AC| ≤ 2 * Real.sqrt (2 * (x ^ 2 + y ^ 2)) := by
  have hs : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  linear_combination mul_le_mul_of_nonneg_left (monogamy P) hs +
    sq_nonneg (x * bellScore P.AC - y * bellScore P.AB)

/-- A fixed Charlie setting can serve as a record of either Alice setting. -/
theorem product_tradeoff (P : Joint Ω) (x z : Fin 2) :
    bellScore P.AB ^ 2 + (2 * P.AC x z) ^ 2 ≤ 8 := by
  have h := (P.data 0 z).record_monogamy (P.data 1 z) (P.common 0 z 1 z)
    (P.hb 0 z) (P.hb 1 z) (P.hc 0 z) (P.hc 1 z)
    (fun i => (P.marginalC i 0 z).trans (P.marginalC i 1 z).symm) x
  simpa only [Remote.score, P.marginalB, P.marginalC, bellScore] using h

/-- At either signed extremum Charlie's score and all four correlations vanish. -/
theorem saturation (P : Joint Ω) (h : bellScore P.AB ^ 2 = 8) :
    bellScore P.AC = 0 ∧ ∀ x z, P.AC x z = 0 := by
  have hz (x z : Fin 2) : P.AC x z = 0 := by
    nlinarith only [product_tradeoff P x z, h]
  exact ⟨by simp [bellScore, hz], hz⟩

end Distinctions.Probe
