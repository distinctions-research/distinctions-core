module
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Moving clocks and reciprocal pulse intervals

Take c = ℏ = 1 along one axis. A rests at x = 0 and B follows x = v t.
The pulse front has unit speed in both directions in A's coordinates.
For a unit emitted interval on A, the two arrival dates on B differ by
1/(1-v) units of coordinate time. For a unit emitted interval on B, the
return difference on A is (1+v)/r. Here r is the moving tick rate divided
by the rest rate. Fixed delays common to consecutive pulses cancel.

The pulse model is a premise. The derivation below asks what is required of
a two-band clock if the two readings agree on a neighborhood of velocities.
Only differences of energies and momenta are constrained. The microscopic
preparation, common signal speed and actual readout are separate problems.

Lean and Mathlib 4.37.1.
-/

@[expose] public section
noncomputable section
namespace MovingClocks
open Filter Topology

def forward (v r : ℝ) := r / (1 - v)
def backward (v r : ℝ) := (1 + v) / r

def Reciprocal (v r : ℝ) : Prop :=
  -1 < v ∧ v < 1 ∧ 0 < r ∧ forward v r = backward v r

theorem reciprocal_iff {v r : ℝ} (lo : -1 < v) (hi : v < 1) (pos : 0 < r) :
    Reciprocal v r ↔ r^2 = 1 - v^2 := by
  have hv : 1 - v ≠ 0 := by linarith
  simp only [Reciprocal, lo, hi, pos, true_and, forward, backward,
    div_eq_div_iff hv pos.ne']
  constructor <;> intro h <;> linarith

/-- A velocity-independent transfer oscillation cannot be the desired clock. -/
theorem fixed_lag_fails {v : ℝ} (hv : v ≠ 0) : ¬ Reciprocal v 1 := by
  intro h
  have he := (reciprocal_iff h.1 h.2.1 h.2.2.1).mp h
  exact hv (sq_eq_zero_iff.mp (by linarith))

theorem fixed_lag_example :
    forward (3/5) 1 = 5/2 ∧ backward (3/5) 1 = 8/5 ∧
      Reciprocal (3/5) (4/5) := by
  norm_num [Reciprocal, forward, backward]

/-- A local band energy E and momentum p selected for each packet velocity. -/
structure Carrier where
  E : ℝ → ℝ
  p : ℝ → ℝ

/-- Group velocity equals the velocity at which the phase is read. -/
def Travels (A : Carrier) (v : ℝ) : Prop :=
  DifferentiableAt ℝ A.p v ∧ HasDerivAt A.E v (A.p v)

def phase (A : Carrier) (v : ℝ) := A.E (A.p v) - v * A.p v

def beat (A B : Carrier) (v : ℝ) := phase A v - phase B v

theorem phase_derivative {A : Carrier} {v : ℝ} (h : Travels A v) :
    HasDerivAt (phase A) (-(A.p v)) v := by
  have hp := h.1.hasDerivAt
  have hd := (h.2.comp v hp).fun_sub ((hasDerivAt_id' v).fun_mul hp)
  have he : v * deriv A.p v - (1 * A.p v + v * deriv A.p v) = -A.p v := by ring
  rw [he] at hd
  exact hd

theorem beat_derivative {A B : Carrier} {v : ℝ} (ha : Travels A v) (hb : Travels B v) :
    HasDerivAt (beat A B) (-(A.p v - B.p v)) v := by
  have hx : -(A.p v - B.p v) = -(A.p v) - -(B.p v) := by ring
  rw [hx]
  exact (phase_derivative ha).fun_sub (phase_derivative hb)

/-- The rest rate is supplied independently. Every velocity in the test
uses one fixed calibration. -/
def PassesNear (A B : Carrier) (w v : ℝ) : Prop :=
  ∀ᶠ u in 𝓝 v, Reciprocal u (beat A B u / w)

theorem necessary_recoil {A B : Carrier} {w v : ℝ}
    (hw : 0 < w) (ha : Travels A v) (hb : Travels B v) (h : PassesNear A B w v) :
    beat A B v * (A.p v - B.p v) = w^2 * v ∧
    beat A B v * (A.E (A.p v) - B.E (B.p v)) = w^2 := by
  have law : (fun u => beat A B u * beat A B u) =ᶠ[𝓝 v]
      (fun u => w^2 * (1 - u*u)) := by
    filter_upwards [h] with u hu
    have he := (reciprocal_iff hu.1 hu.2.1 hu.2.2.1).mp hu
    rw [div_pow] at he
    have hx := (div_eq_iff (pow_ne_zero 2 hw.ne')).mp he
    linarith
  have d := beat_derivative ha hb
  have dv := hasDerivAt_id' v
  have hl := (d.fun_mul d).congr_of_eventuallyEq law.symm
  have hr := ((dv.fun_mul dv).const_sub 1).const_mul (w^2)
  have hp : beat A B v * (A.p v - B.p v) = w^2 * v := by linarith [hl.unique hr]
  refine ⟨hp, ?_⟩
  have de : A.E (A.p v) - B.E (B.p v) = beat A B v + v * (A.p v - B.p v) := by
    unfold beat phase
    ring
  rw [de, mul_add, mul_left_comm (beat A B v) v, hp]
  linarith [law.eq_of_nhds]

theorem equal_momentum_fails {A B : Carrier} {w v : ℝ}
    (hw : 0 < w) (hv : v ≠ 0) (ha : Travels A v) (hb : Travels B v)
    (same : A.p v = B.p v) : ¬ PassesNear A B w v := by
  intro h
  have bad := (necessary_recoil hw ha hb h).1
  rw [same, sub_self, mul_zero] at bad
  exact mul_ne_zero (pow_ne_zero 2 hw.ne') hv bad.symm

end MovingClocks

#print axioms MovingClocks.fixed_lag_example
#print axioms MovingClocks.necessary_recoil
#print axioms MovingClocks.equal_momentum_fails
