module

public import Distinctions.Formation.Polynomial
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Algebraic barriers for the launch threshold

How a System Forms §18. This is a different certificate from the time
stepping in lab/certify.py. Write p = √q = 1 - occupancy. Multiplying
the exposure-time vector field by 3p removes division at p = 0. It gives

    dp/ds = 1 - 3(1 + 4w/5)p(1-p)
    dw/ds = 6pw(11/25 - 4w/5).

Parameterize two comparison curves by x ≥ 0, with common first
coordinate p = 0.636083 x/(1+x). The sign of the determinant of the
curve tangent and the vector field gives strict one-sided crossing.
All signs are checked on the entire ray by exact integer coefficients.

The numerical fit only supplied candidate coefficients. The kernel proves
the inequalities independently. The passage from these inequalities to a
long-time dynamical conclusion needs a comparison theorem. See Launch.lean
for the comparison assuming an increasing critical branch.
-/

namespace Distinctions.Formation.Barrier

def pNum : Poly := [0, 636083]
def pDen : Poly := [1000000, 1000000]

def den : Poly := [1000000000000, 18000000000000, 153000000000000, 816000000000000,
  3060000000000000, 8568000000000000, 18564000000000000, 31824000000000000, 43758000000000000,
  48620000000000000, 43758000000000000, 31824000000000000, 18564000000000000, 8568000000000000,
  3060000000000000, 816000000000000, 153000000000000, 18000000000000, 1000000000000]

def lower : Poly := [67806060370, 1220509186660, 10406078638944, 55880511678381,
  211984382892157, 603992970483585, 1341196375390101, 2378416186255608, 3419507049838889,
  4031049653816809, 3913837283681999, 3136623587323064, 2071109576051778, 1114235471320695,
  482734235520936, 162774690652883, 40503861706436, 6630952001801, 549989273595]

def upper : Poly := [67830060370, 1220940986660, 10409747238944, 55900068478381,
  212057686892157, 604198126483585, 1341640673790101, 2379177487055608, 3420553352238889,
  4032211671816809, 3914882613681999, 3137383473723064, 2071552636851778, 1114439865720695,
  482807199520936, 162794138652883, 40507506506436, 6631380601801, 550013073595]

/-- Numerator of the first component, with denominator 5 den pDen². -/
def firstNum (b : Poly) : Poly :=
  sub (scale 5 (mul den (mul pDen pDen)))
      (scale 3 (mul (add (scale 5 den) (scale 4 b)) (mul pNum (sub pDen pNum))))

/-- Numerator of the oriented determinant, with denominator 25 den³ pDen³. -/
def detNum (b : Poly) : Poly :=
  sub (scale 6 (mul (mul pNum b)
       (mul (sub (scale 11 den) (scale 20 b)) (mul (cross pNum pDen) den))))
      (scale 5 (mul pDen (mul (cross b den) (firstNum b))))

section Coefficients

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem lower_coeff : positive (scale (-1) (detNum lower)) = true := by decide +kernel
theorem upper_coeff : positive (detNum upper) = true := by decide +kernel
theorem first_coeff : positive (firstNum lower) = true := by decide +kernel

end Coefficients

noncomputable section

def p := ratio pNum pDen

def w (b : Poly) := ratio b den

def first (u v : ℝ) := 1 - 3 * (1 + 4 / 5 * v) * u * (1 - u)

def second (u v : ℝ) := 6 * u * v * (11 / 25 - 4 / 5 * v)

def orientation (b : Poly) (x : ℝ) :=
  deriv p x * second (p x) (w b x) - deriv (w b) x * first (p x) (w b x)

private theorem den_pos {x : ℝ} (hx : 0 ≤ x) : 0 < ev den x := ev_pos (by decide) hx

private theorem pDen_pos {x : ℝ} (hx : 0 ≤ x) : 0 < ev pDen x := ev_pos (by decide) hx

theorem p_increasing {x : ℝ} (hx : 0 ≤ x) : 0 < deriv p x := by
  rw [p, ratio_deriv _ _ _ (pDen_pos hx).ne']
  exact div_pos (ev_pos (by decide) hx) (pow_pos (pDen_pos hx) _)

theorem first_eq (b : Poly) {x : ℝ} (hx : 0 ≤ x) :
    first (p x) (w b x) = ev (firstNum b) x / (5 * ev den x * ev pDen x ^ 2) := by
  have hu := den_pos hx
  have hv := pDen_pos hx
  simp only [first, p, w, ratio, firstNum, ev_add, ev_sub, ev_mul, ev_scale, Int.cast_ofNat]
  field_simp
  ring

theorem orientation_eq (b : Poly) {x : ℝ} (hx : 0 ≤ x) :
    orientation b x = ev (detNum b) x / (25 * ev den x ^ 3 * ev pDen x ^ 3) := by
  have hu := den_pos hx
  have hv := pDen_pos hx
  rw [orientation, first_eq _ hx, p, w, ratio_deriv _ _ _ hu.ne', ratio_deriv _ _ _ hv.ne']
  simp only [second, ratio, detNum, ev_sub, ev_mul, ev_scale, Int.cast_ofNat]
  field_simp
  ring

/-- For a point on the lower curve the vector field points below the
curve and toward increasing p. On the upper curve it points above. -/
theorem barrier_signs {x : ℝ} (hx : 0 ≤ x) :
    orientation lower x < 0 ∧ 0 < first (p x) (w lower x) ∧ 0 < orientation upper x := by
  have hd : 0 < 25 * ev den x ^ 3 * ev pDen x ^ 3 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (den_pos hx) _)) (pow_pos (pDen_pos hx) _)
  have hlo := ev_pos lower_coeff hx
  simp only [ev_scale, Int.cast_neg, Int.cast_one, neg_one_mul, neg_pos] at hlo
  rw [orientation_eq _ hx, first_eq _ hx, orientation_eq _ hx]
  exact ⟨div_neg_of_neg_of_pos hlo hd,
    div_pos (ev_pos first_coeff hx)
      (mul_pos (mul_pos (by norm_num) (den_pos hx)) (pow_pos (pDen_pos hx) _)),
    div_pos (ev_pos upper_coeff hx) hd⟩

theorem launches :
    ((26039 : ℝ) / 100000) ^ 2 < w lower 0 ∧ w upper 0 < ((26046 : ℝ) / 100000) ^ 2 := by
  norm_num [w, ratio, ev, lower, upper, den]

theorem decay_endpoint :
    1/2 < p (10^7) ∧ (108/25) * p (10^7) * (1 - p (10^7)) < 1 := by
  norm_num [p, ratio, pNum, pDen, ev]

theorem survival_endpoint :
    1/2 < p (10^6) ∧ (108/25) * p (10^6) * (1 - p (10^6)) > 1 ∧
    11/20 < w upper (10^6) := by
  norm_num [p, ratio, pNum, pDen, ev, w, upper, den]

end

end Distinctions.Formation.Barrier
