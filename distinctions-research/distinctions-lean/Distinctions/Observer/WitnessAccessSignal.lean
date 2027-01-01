module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# What the two signals reveal about the resident

Each of the four amplitudes is an operator on the resident. Its Born weight
is A†A. This computes effects before evaluating a state, so coherence between
different resident signs is allowed. Common factors cancel in each ratio.

For matrix applications take ω(A) to be the real part of the trace of the
resident density times A. Positivity is used only for bounds.
The convention is true for +1 and false for −1. Joint basis order is 00,01,10,11.
-/

namespace Distinctions.Observer.WitnessAccess.Signal

variable {A : Type*} [Ring A] [StarRing A]

/-- J implements the imaginary unit and D controls the exchange. -/
structure Control (A : Type*) [Ring A] [StarRing A] where
  J : A
  D : A
  jsq : J * J = -1
  dsq : D * D = 1
  skew : star J = -J
  self : star D = D
  comm : D * J = J * D

structure Pair (A : Type*) where
  a : A
  b : A
  c : A
  d : A

def signed (s : Bool) (x : A) := if s then x else -x

def effect (x : A) := star x * x

def zRead (v : Pair A) (s : Bool) :=
  if s then effect v.a + effect v.b else effect v.c + effect v.d

namespace Control

variable (C : Control A)

def K := C.J * C.D

theorem skewK : star C.K = -C.K := by
  rw [K, star_mul, C.self, C.skew, mul_neg, C.comm]

theorem squareK : C.K * C.K = -1 := by
  rw [K, ← mul_assoc, mul_assoc C.J C.D, C.comm,
    ← mul_assoc, C.jsq, mul_assoc, C.dsq, mul_one]

theorem KJ : C.K * C.J = -C.D := by
  rw [K, mul_assoc, C.comm, ← mul_assoc, C.jsq, neg_mul, one_mul]

theorem JK : C.J * C.K = -C.D := by
  rw [K, ← mul_assoc, C.jsq, neg_mul, one_mul]

/-- A common resident unitary after the gate leaves each effect unchanged. -/
theorem post_unitary (V x : A) (h : star V * V = 1) :
    effect (V * x) = effect x := by
  rw [effect, star_mul, ← mul_assoc, mul_assoc (star x), h, mul_one, effect]

/-- One output component of I − iDF, with u the direct term and v the swapped one. -/
def path (u v : A) := u - C.K * v

/-- Twice the gate on the symmetric and antisymmetric subspaces factors
through the scaled exchange path. -/
theorem sectors (u v : A) :
    (u + v) + C.K * (u - v) = (1 + C.K) * C.path u v := by
  rw [path, add_mul, one_mul, mul_sub, mul_sub, ← mul_assoc, C.squareK]
  noncomm_ring

theorem sector_effect (u v : A) :
    effect ((u + v) + C.K * (u - v)) = effect (C.path u v) + effect (C.path u v) := by
  have norm : star (1 + C.K) * (1 + C.K) = 1 + 1 := by
    rw [star_add, star_one, C.skewK, add_mul, one_mul, neg_mul, mul_add, mul_one, C.squareK]
    abel
  rw [C.sectors, effect, star_mul, ← mul_assoc, mul_assoc (star (C.path u v)), norm]
  simp only [mul_add, mul_one, add_mul, effect]

def exchange (v : Pair A) : Pair A :=
  ⟨C.path v.a v.a, C.path v.b v.c, C.path v.c v.b, C.path v.d v.d⟩

/-- Product of (1,s) and (1,it), omitting the common factor 1/2. -/
def xy (s t : Bool) : Pair A :=
  ⟨1, signed t C.J, signed s 1, signed s (signed t C.J)⟩

/-- The predicted first Z is −st. These are the two complementary effects
on the resident, before division by eight. -/
theorem z_effects (s t : Bool) :
    zRead (C.exchange (C.xy s t)) (!(s == t)) = 4 + (C.D + C.D) ∧
    zRead (C.exchange (C.xy s t)) (s == t) = 4 - (C.D + C.D) := by
  have four : (4 : A) = 1+1+1+1 := by norm_num
  cases s <;> cases t <;> constructor <;>
    simp [zRead, exchange, path, xy, signed, effect, C.KJ, C.skewK, C.skew, C.self,
      mul_sub, sub_mul, add_mul, mul_add, C.squareK, C.jsq, C.JK, C.dsq, C.comm] <;>
    rw [four] <;> abel

/-- The ratio of successful weight to total weight for any resident state.
Only the additive, normalized part of its expectation functional is needed. -/
noncomputable def success (ω : A →+ ℝ) (s t : Bool) :=
  let v := C.exchange (C.xy s t)
  let yes := ω (zRead v (!(s == t)))
  let no := ω (zRead v (s == t))
  yes / (yes + no)

theorem success_eq (ω : A →+ ℝ) (unit : ω 1 = 1) (s t : Bool) :
    C.success ω s t = 1/2 + ω C.D / 4 := by
  have four : ω 4 = 4 := by
    rw [show (4 : A) = 1 + 1 + 1 + 1 by norm_num]
    simp only [map_add, unit]
    norm_num
  obtain ⟨yes,no⟩ := C.z_effects s t
  simp only [success, yes, no, map_add, map_sub, four]
  rw [show 4 + (ω C.D + ω C.D) + (4 - (ω C.D + ω C.D)) = 8 by ring]
  ring

theorem success_signs (ω : A →+ ℝ) (unit : ω 1 = 1) (s t : Bool) :
    (ω C.D = 1 → C.success ω s t = 3/4) ∧
    (ω C.D = -1 → C.success ω s t = 1/4) := by
  rw [C.success_eq ω unit]
  constructor <;> intro h <;> rw [h] <;> norm_num

/-- The opposite input 01 emerges with two nonzero operator amplitudes. -/
def probe := C.exchange ⟨0,1,0,0⟩

theorem probe_eq : C.probe = ⟨0,1,-C.K,0⟩ := by
  simp [probe, exchange, path]

/-- Project on X sign x and Y sign y. The bra is (1,x) ⊗ (1,−iy).
The common amplitude denominator is 2√2. -/
def readXY (x y : Bool) (v : Pair A) :=
  (v.a - signed y (C.J * v.b)) + signed x (v.c - signed y (C.J * v.d))

theorem parity_effect (x y : Bool) :
    effect (C.readXY x y C.probe) =
      (1 + signed (x == y) C.D) + (1 + signed (x == y) C.D) := by
  rw [C.probe_eq]
  cases x <;> cases y <;>
    simp [readXY, signed, effect, C.skew, C.skewK, mul_sub, sub_mul, mul_add, add_mul,
      C.jsq, C.squareK, C.JK, C.KJ] <;> abel

/-- Reading both signs on the opposite input, with the amplitude denominator squared. -/
noncomputable def joint (ω : A →+ ℝ) (x y : Bool) :=
  ω (effect (C.readXY x y C.probe)) / 8

theorem joint_eq (ω : A →+ ℝ) (unit : ω 1 = 1) (x y : Bool) :
    C.joint ω x y = (1 + signed (x == y) (ω C.D))/4 := by
  rw [joint, C.parity_effect]
  cases x <;> cases y <;>
    simp [signed, map_add, map_neg, unit] <;> ring

theorem fair_marginals (ω : A →+ ℝ) (unit : ω 1 = 1) (s : Bool) :
    C.joint ω s true + C.joint ω s false = 1/2 ∧
    C.joint ω true s + C.joint ω false s = 1/2 := by
  cases s <;> constructor <;> simp [C.joint_eq ω unit, signed] <;> ring

/-- For p = +1, add ++ and −−. For p = −1, add +− and −+.
The control is measured without a prior assumption of diagonal resident states. -/
noncomputable def parity (ω : A →+ ℝ) (p : Bool) :=
  C.joint ω true p + C.joint ω false (!p)

theorem parity_eq (ω : A →+ ℝ) (unit : ω 1 = 1) (p : Bool) :
    C.parity ω p = ω (1 + signed p C.D) / 2 := by
  cases p <;> simp [parity, C.joint_eq ω unit, signed, map_add, unit] <;> ring

theorem parity_certain (ω : A →+ ℝ) (unit : ω 1 = 1) (p : Bool)
    (sign : ω C.D = signed p 1) :
    C.parity ω p = 1 ∧ C.parity ω (!p) = 0 := by
  cases p <;> constructor <;>
    norm_num [C.parity_eq ω unit, map_add, unit, sign, signed]

/-- An operator-valued Gram matrix. Tracing out the second signal gives
the first marginal, in the same scaled coordinates. -/
def gram (v : Pair A) : Pair A :=
  ⟨effect v.a + effect v.b, star v.c * v.a + star v.d * v.b,
   star v.a * v.c + star v.b * v.d, effect v.c + effect v.d⟩

def swap (v : Pair A) : Pair A := ⟨v.a, v.c, v.b, v.d⟩

/-- Both reduced matrices are I/2 after dividing by the common trace two. -/
theorem both_mixed :
    gram C.probe = ⟨1,0,0,1⟩ ∧ gram (swap C.probe) = ⟨1,0,0,1⟩ := by
  rw [C.probe_eq]
  simp [gram, swap, effect, C.skewK, C.squareK]

/-- Action of the joint X ⊗ Y observable in the computational basis. -/
def observable (v : Pair A) : Pair A :=
  ⟨-(C.J * v.d), C.J * v.c, -(C.J * v.b), C.J * v.a⟩

/-- The parity observable on the outgoing signals acts exactly as D on
the incoming resident. This is an identity of amplitudes. -/
theorem intertwines :
    C.observable C.probe =
      ⟨C.probe.a * C.D, C.probe.b * C.D, C.probe.c * C.D, C.probe.d * C.D⟩ := by
  have kd : C.K * C.D = C.J := by rw [K, mul_assoc, C.dsq, mul_one]
  simp [C.probe_eq, observable, C.JK, kd]

/-- The operator left on the resident by reading a pair of signs is a
phase times twice the corresponding sign projector, in scaled units. -/
theorem read_projector (x y : Bool) :
    C.readXY x y C.probe = -(signed y C.J) * (1 + signed (x == y) C.D) := by
  rw [C.probe_eq]
  cases x <;> cases y <;> simp [readXY, signed, K, mul_add]

/-- Positivity is needed for probability bounds. The calibration formulas
above hold even for a signed, normalized additive functional. -/
theorem bounds (ω : A →+ ℝ) (unit : ω 1 = 1) (positive : ∀ a, 0 ≤ ω (effect a))
    (s t : Bool) : 1/4 ≤ C.success ω s t ∧ C.success ω s t ≤ 3/4 := by
  have pos := positive (C.readXY true true C.probe)
  have neg := positive (C.readXY true false C.probe)
  simp [C.parity_effect, signed, map_add, unit] at pos neg
  rw [C.success_eq ω unit]
  constructor <;> linarith

/-- Even a weak uniform bound forces independence of the control. The
occupancy premise says every nonempty negative sector can be tested
by an allowed resident preparation. Only one input sign pair is needed. -/
theorem uniform (allowed : (A →+ ℝ) → Prop) (s t : Bool)
    (occupied : C.D ≠ 1 → ∃ ω, allowed ω ∧ ω 1 = 1 ∧ ω C.D = -1)
    (guarantee : ∀ ω, allowed ω → 1/2 ≤ C.success ω s t) :
    C.D = 1 ∧ ∀ ω : A →+ ℝ, ω 1 = 1 → ∀ x y, C.success ω x y = 3/4 := by
  have h : C.D = 1 := by
    by_contra wrong
    obtain ⟨ω,ok,unit,neg⟩ := occupied wrong
    have bound := guarantee ω ok
    rw [(C.success_signs ω unit s t).2 neg] at bound
    norm_num at bound
  refine ⟨h, fun ω unit x y => (C.success_signs ω unit x y).1 ?_⟩
  rw [h, unit]

end Control
end Distinctions.Observer.WitnessAccess.Signal
