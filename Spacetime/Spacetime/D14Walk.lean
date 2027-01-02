module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-! Pointwise algebra for the short discrete walk. The variables X and W
are squared directional derivatives of x and ω, respectively. We take the
squared chain-rule equation as input, so these implications do not presume
a branch choice for the inverse cosine. -/

namespace Honeycomb14.Walk

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The coefficient of the squared phase derivative when
cos ω = 1 - q (1-x²). -/
def phase (q x : K) : K := 1 - (1-q*(1-x^2))^2

/-- Exact decomposition of the velocity deficit. The first term uses
the current bound. The second term gives strictness even if it saturates. -/
theorem deficit {q x X W : K} (chain : phase q x * W = 4*q^2*x^2*X) :
    phase q x * (4*q-3*W) =
      4*q^2 * (x^2*(2*(1-x^2)-3*X) + (2-q)*(1-x^2)^2) := by
  unfold phase at *
  linarith only [chain]

/-- On a regular phase, all 0 < q ≤ 2 give W ≤ 4q/3. The zero-sine
cases require either a limit of regular slopes or a separate hypothesis. -/
theorem sharpBound {q x X W : K} (lo : 0 < q) (hi : q ≤ 2)
    (inside : x^2 < 1) (regular : q*(1-x^2) < 2)
    (current : 3*X ≤ 2*(1-x^2)) (chain : phase q x * W = 4*q^2*x^2*X) :
    W ≤ 4*q/3 := by
  have h : 0 < phase q x := by
    have e : phase q x = q*(1-x^2)*(2-q*(1-x^2)) := by unfold phase; ring
    rw [e]
    exact mul_pos (mul_pos lo (sub_pos.mpr inside)) (sub_pos.mpr regular)
  have g : 0 ≤ phase q x * (4*q-3*W) := by
    rw [deficit chain]
    exact mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr current))
        (mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg _)))
  have k := nonneg_of_mul_nonneg_right g h
  linarith only [k]

/-- The interior speed estimate is strict for every q below two. -/
theorem sharpStrict {q x X W : K} (lo : 0 < q) (hi : q < 2)
    (inside : x^2 < 1) (current : 3*X ≤ 2*(1-x^2))
    (chain : phase q x * W = 4*q^2*x^2*X) : W < 4*q/3 := by
  have regular : q*(1-x^2) < 2 := by nlinarith only [hi,mul_nonneg lo.le (sq_nonneg x)]
  have h : 0 < phase q x := by
    have e : phase q x = q*(1-x^2)*(2-q*(1-x^2)) := by unfold phase; ring
    rw [e]
    exact mul_pos (mul_pos lo (sub_pos.mpr inside)) (sub_pos.mpr regular)
  have g : 0 < phase q x * (4*q-3*W) := by
    rw [deficit chain]
    exact mul_pos (by positivity)
      (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr current))
        (mul_pos (sub_pos.mpr hi) (pow_pos (sub_pos.mpr inside) _)))
  have k := pos_of_mul_pos_right g h.le
  linarith only [k]

/-- The maximum-click choice has cos ω = x². -/
theorem fullClickSpeed {x X W : K} (inside : x^2 < 1)
    (current : 3*X ≤ 2*(1-x^2)) (chain : (1-(x^2)^2)*W = 4*x^2*X) :
    W < 4/3 := by
  have e : phase 1 x * W = 4*(1:K)^2*x^2*X := by
    unfold phase
    linarith only [chain]
  have k := sharpStrict (by exact zero_lt_one) (by norm_num) inside current e
  linarith only [k]

/-- At q = 2 and x = 0, the ordinary squared chain equation is 0 = 0.
Here the extra input W = 4 X comes from the local half-angle lift. -/
theorem halfAngleAtZero {X W : K} (current : 3*X ≤ 2) (lifted : W = 4*X) :
    W ≤ 4*(2:K)/3 := by
  linarith only [current, lifted]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The column norm identity evaluated at just two distinct nonzero
squared angles fixes its two coefficients. The coefficients themselves
may be operators in a vector space. -/
theorem twoValues {V : Type*} [AddCommGroup V] [Module K V]
    {a b : V} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (diff : x ≠ y)
    (fx : x • a + x^2 • b = 0) (fy : y • a + y^2 • b = 0) :
    a = 0 ∧ b = 0 := by
  have split (z : K) (hz : z ≠ 0) (h : z • a + z^2 • b = 0) :
      a + z • b = 0 := by
    have e : z • (a + z • b) = 0 := by rw [smul_add, smul_smul, ← sq, h]
    have v := congrArg (fun p : V => z⁻¹ • p) e
    simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul, smul_zero] using v
  have ex := split x hx fx
  have ey := split y hy fy
  have cancel : (x-y) • b = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel (ex.trans ey.symm)
  have v := congrArg (fun p : V => (x-y)⁻¹ • p) cancel
  have hb : b = 0 := by
    simpa only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr diff), one_smul, smul_zero] using v
  exact ⟨by simpa only [hb, smul_zero, add_zero] using ex, hb⟩

/-- Scalar coefficients. The arguments C and L are squared norms of
the extra same-mode term and the mode change. -/
def column (u v C L z : K) : K :=
  (1+z*u)^2 + z*C + z*(1-z)*v^2 + z*L

theorem columnCoefficients {u v C L x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (diff : x ≠ y) (fx : column u v C L x = 1) (fy : column u v C L y = 1) :
    u^2=v^2 ∧ (1+u)^2+C+L=1 := by
  have e (z : K) (hz : column u v C L z = 1) :
      z • (2*u+C+v^2+L) + z^2 • (u^2-v^2) = 0 := by
    simp only [smul_eq_mul]
    unfold column at hz
    linarith only [hz]
  obtain ⟨h1,h2⟩ := twoValues hx hy diff (e x fx) (e y fy)
  exact ⟨sub_eq_zero.mp h2, by linarith only [h1,h2]⟩

/-- The full mode change cannot exceed unit squared norm. Reaching it
removes both competing squared norms. This also applies per unit input
to the corresponding operator identity. -/
theorem clickBound {X C L : K} (hX : 0 ≤ X) (hC : 0 ≤ C)
    (total : X+C+L=1) : L ≤ 1 ∧ (L=1 ↔ X=0 ∧ C=0) := by
  refine ⟨by linarith only [hX,hC,total], ?_⟩
  constructor
  · intro h
    exact ⟨by linarith only [hX,hC,total,h], by linarith only [hX,hC,total,h]⟩
  · rintro ⟨h,k⟩
    linarith only [total,h,k]

theorem clickSaturation {u v C L : K} (hC : 0 ≤ C) (coeff : u^2=v^2)
    (total : (1+u)^2+C+L=1) (full : L=1) :
    u = -1 ∧ C = 0 ∧ (v = 1 ∨ v = -1) := by
  obtain ⟨h,hc⟩ := (clickBound (sq_nonneg _) hC total).2.mp full
  have hu : u = -1 := by linarith only [sq_eq_zero_iff.mp h]
  have e : (v-1)*(v+1)=0 := by rw [hu] at coeff; linarith only [coeff]
  refine ⟨hu, hc, ?_⟩
  rcases mul_eq_zero.mp e with h1|h2
  · exact Or.inl (by linarith only [h1])
  · exact Or.inr (by linarith only [h2])

#print axioms deficit
#print axioms sharpBound
#print axioms sharpStrict
#print axioms fullClickSpeed
#print axioms halfAngleAtZero
#print axioms twoValues
#print axioms columnCoefficients
#print axioms clickBound
#print axioms clickSaturation
end Honeycomb14.Walk
