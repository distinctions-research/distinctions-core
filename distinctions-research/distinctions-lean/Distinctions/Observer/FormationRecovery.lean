module

public import Distinctions.Observer.FormationSpectrum

@[expose] public section

/-!
# From a recovered state to a formation bound

Interpolate the recovered state toward the input until its coefficient
is a known nonnegative upper bound b. This also handles a negative
depolarizing coefficient. The recovery and spectral comparisons are
explicit hypotheses, as are the fidelity laws on the state space.
-/

noncomputable section
namespace Distinctions.Observer.Formation

open Real
open Distinctions.FiniteProbInfo

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}

/-- The root fidelity and the laws used on valid states. -/
structure Fidelity (S : Set E) where
  value : E → E → ℝ
  convex : Convex ℝ S
  le_one : ∀ {x y}, x ∈ S → y ∈ S → value x y ≤ 1
  refl : ∀ {x}, x ∈ S → value x x = 1
  symm : ∀ {x y}, x ∈ S → y ∈ S → value x y = value y x
  concave : ∀ {x}, x ∈ S → ConcaveOn ℝ S (value x)
  triangle : ∀ {x y z}, x ∈ S → y ∈ S → z ∈ S →
    √(1-value x z) ≤ √(1-value x y) + √(1-value y z)

/-- Constant for the fidelity loss when the recovered coefficient is at most b. -/
def coefficient (b : ℝ) : ℝ := 1 / (2 * (1 - √b)^2)

variable (F : Fidelity S) {x y : E} {γ b g : ℝ}

/-- The recovery comparison controls fidelity with the reference y.
No lower bound on γ is needed beyond membership of the recovered state. -/
theorem Fidelity.recovered (hx : x ∈ S) (hy : y ∈ S)
    (hr : γ • x + (1-γ) • y ∈ S) (hγ : γ ≤ b) (hb : 0 ≤ b) (hb' : b < 1)
    (hg : exp (-g/2) ≤ F.value x (γ • x + (1-γ) • y)) :
    1 - F.value x y ≤ coefficient b * g := by
  let t := (1-b)/(1-γ)
  have hd : 0 < 1-γ := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by linarith))
  have hmul : t * (1-γ) = 1-b := div_mul_cancel₀ _ hd.ne'
  have mix : (1-t) • x + t • (γ • x + (1-γ) • y) = b • x + (1-b) • y := by
    rw [smul_add t, smul_smul, smul_smul, ← add_assoc, ← add_smul,
      show 1-t+t*γ = b by linarith, hmul]
  have hz : b • x + (1-b) • y ∈ S := F.convex hx hy hb (by linarith) (by ring)
  have hc := (F.concave hx).2 hx hr ht' ht (by ring)
  rw [mix, F.refl hx, smul_eq_mul, smul_eq_mul] at hc
  have hm : 1 - F.value x (b • x + (1-b) • y) ≤ g/2 := by
    linarith only [hc, mul_nonneg ht' (sub_nonneg.mpr (F.le_one hx hr)),
      Real.add_one_le_exp (-g/2), hg]
  have hu := (F.concave hy).2 hx hy hb (sub_nonneg.mpr hb'.le) (by ring)
  rw [smul_eq_mul, smul_eq_mul, F.refl hy, F.symm hy hx, F.symm hy hz] at hu
  have hv := sqrt_le_sqrt (show 1 - F.value (b • x + (1-b) • y) y ≤
      b * (1 - F.value x y) by linarith)
  rw [sqrt_mul hb] at hv
  have hpos : 0 < 1 - √b := sub_pos.mpr (by simpa using (sqrt_lt_sqrt hb hb'))
  have hh : (1-√b) * √(1-F.value x y) ≤ √(1-F.value x (b • x + (1-b) • y)) := by
    linarith only [hv, F.triangle hx hz hy]
  have hsq := pow_le_pow_left₀ (mul_nonneg hpos.le (sqrt_nonneg _)) hh 2
  rw [mul_pow, sq_sqrt (sub_nonneg.mpr (F.le_one hx hy)),
      sq_sqrt (sub_nonneg.mpr (F.le_one hx hz))] at hsq
  rw [coefficient, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hsq, hm]

/-- One visit, from a recovery certificate and the two spectral comparisons. -/
theorem Fidelity.formation {I J : Type*} [Fintype I] [Fintype J]
    (U : Overlap I J) (L : Law I) (R : Law J) {d : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hr : γ • x + (1-γ) • y ∈ S)
    (hγ : γ ≤ b) (hb : 0 ≤ b) (hb' : b < 1)
    (hg : exp (-g/2) ≤ F.value x (γ • x + (1-γ) • y))
    (h : U.Dominated L R (d^2)) (ha : (F.value x y)^2 ≤ U.affinity L R) :
    U.entropy L R ≤ 4*coefficient b*g * (2 + log (1 + (1+d^2)/(4*coefficient b*g))) :=
  U.rigidity_bound L R h ha (F.recovered hx hy hr hγ hb hb' hg)

end Distinctions.Observer.Formation
