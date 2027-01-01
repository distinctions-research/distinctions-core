module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
# Rational assembly-price certificate

How a System Forms §18 and lab/rate_certificate.py. All data below are
rationals. These checks concern arithmetic on the truncated series. They
do not establish the analytic remainder estimates or the coding theorem.
-/

namespace Distinctions.Formation.Rate

def expLo (x : ℚ) : ℚ :=
  ((List.range 20).map fun k => x ^ k / (Nat.factorial k : ℚ)).sum

def expHi (x : ℚ) : ℚ := expLo x + 2 * x ^ 20 / Nat.factorial 20

def logLo (x : ℚ) : ℚ :=
  let y := (x - 1) / (x + 1)
  2 * ((List.range 10).map fun (k : ℕ) => y ^ (2 * k + 1) / (2 * (k : ℚ) + 1)).sum

def logHi (x : ℚ) : ℚ :=
  let y := (x - 1) / (x + 1)
  logLo x + 2 * y ^ 21 / (21 * (1 - y ^ 2))

def average (f : ℚ → ℚ) : ℚ := 13/25 * f (63/65) + 12/25 * f (3/5)
def lo : ℚ := 79681/100000
def hi : ℚ := 79682/100000
def tilt : ℚ := 53/100

def phiHi := average fun w =>
  logHi ((expHi (tilt * w) + 1 / expLo (tilt * w)) / 2)

def phiLo := average fun w =>
  logLo ((expLo (tilt * w) + 1 / expHi (tilt * w)) / 2)

def mLo := average fun w =>
  let a := expLo (tilt * w)
  w * (a ^ 2 - 1) / (a ^ 2 + 1)

def mHi := average fun w =>
  let b := expHi (tilt * w)
  w * (1 - 2 / (b ^ 2 + 1))

def overlapUpper := (960/10000 * logHi 2 + hi * phiHi) / tilt
def achievedCost := hi * (tilt * mHi - phiLo) / logLo 2
def achievedOverlap := lo * mLo

section Checks

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem giant_signs :
    1 < expLo (2 * lo) * (1 - lo) ∧ expHi (2 * hi) * (1 - hi) < 1 := by
  decide +kernel

theorem overlap_bound : overlapUpper < 26035/100000 := by decide +kernel

theorem cost_bound : achievedCost < 9612/100000 := by decide +kernel

theorem construction_bound : 26048/100000 < achievedOverlap := by decide +kernel

end Checks

/-- Arithmetic consequences for a critical price r and alignment z.
Here α is the giant fraction, L is log 2, F is φ(0.53) and v is φ′(0.53).
The real analytic enclosures, the converse and the tilted achievability
inequality from §§13–14 are hypotheses. -/
theorem rate_bracket {α L F v r z : ℝ}
    (hα : (lo : ℝ) ≤ α ∧ α ≤ (hi : ℝ))
    (hL : (logLo 2 : ℝ) ≤ L ∧ L ≤ (logHi 2 : ℝ))
    (hF : (phiLo : ℝ) ≤ F ∧ F ≤ (phiHi : ℝ))
    (hv : (mLo : ℝ) ≤ v ∧ v ≤ (mHi : ℝ))
    (hz : 26039/100000 < z ∧ z < 26046/100000)
    (converse : 53/100 * z ≤ r * L + α * F)
    (achieve : z < α * v → r * L ≤ α * (53/100 * v - F)) :
    960/10000 < r ∧ r < 962/10000 := by
  have ha : (79681 : ℝ)/100000 ≤ α ∧ α ≤ 79682/100000 := by
    simpa [lo, hi] using hα
  have hL₁ : (693147 : ℝ)/1000000 ≤ L :=
    le_trans (by simpa using (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : 693147/1000000 ≤ logLo 2)) hL.1
  have hL₂ : L ≤ 693148/1000000 :=
    hL.2.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : logHi 2 ≤ 693148/1000000))
  have hF₁ : (89659 : ℝ)/1000000 ≤ F :=
    le_trans (by simpa using (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : 89659/1000000 ≤ phiLo)) hF.1
  have hF₂ : F ≤ 89660/1000000 :=
    hF.2.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : phiHi ≤ 89660/1000000))
  have hv₁ : (326916 : ℝ)/1000000 ≤ v :=
    le_trans (by simpa using (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : 326916/1000000 ≤ mLo)) hv.1
  have hv₂ : v ≤ 326917/1000000 :=
    hv.2.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : mHi ≤ 326917/1000000))
  have hα₀ : 0 ≤ α := by linarith only [ha]
  have hL₀ : 0 ≤ L := by linarith only [hL₁]
  constructor
  · apply lt_of_not_ge
    intro hr
    have h₁ := mul_le_mul hr hL₂ hL₀ (by norm_num)
    have h₂ := mul_le_mul ha.2 hF₂ (by linarith only [hF₁]) (by norm_num)
    linarith only [converse, h₁, h₂, hz.1]
  · apply lt_of_not_ge
    intro hr
    have hm := mul_le_mul ha.1 hv₁ (by norm_num) hα₀
    have h₁ := mul_le_mul hr hL₁ (by norm_num) (by linarith only [hr])
    have h₂ := mul_le_mul ha.2
      (show 53/100 * v - F ≤ 53/100 * (326917/1000000) - 89659/1000000 by
        linarith only [hv₂, hF₁])
      (by linarith only [hv₁, hF₂]) (by norm_num)
    linarith only [h₁, h₂, achieve (by linarith only [hm, hz.2])]

end Distinctions.Formation.Rate
