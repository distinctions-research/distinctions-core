module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

/-!
# What a retry must keep

The completed and unfinished outputs can have arbitrary finite dimensions.
Only two outputs are distinguished. Internal attempts within either output
are free to interfere. A single old binary answer must survive on failure.

The incoming ground vector witnesses an operator inequality. No preparation
of that vector is required. The joint commutant test and availability of
a protected bit in a given physical model are separate obligations.
-/

@[expose] public section
noncomputable section
namespace Retry
open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
  {S : Matrix κ ι ℂ} {F : Matrix τ ι ℂ} {H P : Matrix ι ι ℂ}
  {a b r c : ℝ}

/-- Orthogonality of the two classes of returned vectors. -/
def Protect (F : Matrix τ ι ℂ) (P : Matrix ι ι ℂ) : Prop :=
  (F * P)ᴴ * (F * (1 - P)) = 0

omit [DecidableEq τ] in
/-- A sharp readout on the unfinished output suffices. -/
theorem of_readout {Q : Matrix τ τ ℂ} (hq : Q.IsHermitian)
    (yes : Q * (F * P) = F * P) (no : Q * (F * (1 - P)) = 0) :
    Protect F P := by
  unfold Protect
  rw [← yes, conjTranspose_mul, hq.eq, Matrix.mul_assoc, no, Matrix.mul_zero]

omit [DecidableEq κ] [DecidableEq τ] in
theorem keeps_effect (iso : Sᴴ * S + Fᴴ * F = 1)
    (hp : P.IsHermitian) (h : Protect F P) :
    Sᴴ * S * P = P * (Sᴴ * S) := by
  unfold Protect at h
  rw [conjTranspose_mul, hp.eq, ← Matrix.mul_assoc, Matrix.mul_assoc P,
      Matrix.mul_sub, Matrix.mul_one] at h
  have left := sub_eq_zero.mp h
  have right := congrArg Matrix.conjTranspose left
  simp only [conjTranspose_mul, hp.eq, conjTranspose_conjTranspose] at right
  rw [eq_sub_of_add_eq iso, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      right, ← Matrix.mul_assoc, ← left]

def ScalarJoint (H P : Matrix ι ι ℂ) : Prop :=
  ∀ A : Matrix ι ι ℂ, A * H = H * A → A * P = P * A →
    ∃ p : ℂ, A = p • (1 : Matrix ι ι ℂ)

/-- A normalized column at the bottom of the incoming spectrum. -/
def Ground (H : Matrix ι ι ℂ) (a : ℝ) : Prop :=
  a • (1 : Matrix ι ι ℂ) ≤ H ∧
    ∃ X : Matrix ι Unit ℂ, Xᴴ * X = 1 ∧ H * X = a • X

/-- Boundary accounting with a possible lower failure floor r and subsidy c.
All output energies, even those of ancillary systems, belong in D and B. -/
def Account (S : Matrix κ ι ℂ) (F : Matrix τ ι ℂ) (H : Matrix ι ι ℂ)
    (b r c : ℝ) : Prop :=
  ∃ (D : Matrix κ κ ℂ) (B : Matrix τ τ ℂ),
    b • (1 : Matrix κ κ ℂ) ≤ D ∧ r • (1 : Matrix τ τ ℂ) ≤ B ∧
    Sᴴ * D * S + Fᴴ * B * F ≤ H + c • (1 : Matrix ι ι ℂ)

structure Service (S : Matrix κ ι ℂ) (F : Matrix τ ι ℂ) (H P : Matrix ι ι ℂ)
    (a : ℝ) : Prop where
  iso : Sᴴ * S + Fᴴ * F = 1
  stationary : Sᴴ * S * H = H * (Sᴴ * S)
  hermitian : P.IsHermitian
  project : P * P = P
  safe : Protect F P
  joint : ScalarJoint H P
  ground : Ground H a

def Request (S : Matrix κ ι ℂ) (F : Matrix τ ι ℂ) (H P : Matrix ι ι ℂ)
    (a b : ℝ) : Prop :=
  Service S F H P a ∧ Account S F H b a 0

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem compress {A B : Matrix κ κ ℂ} (h : A ≤ B) (C : Matrix κ ι ℂ) :
    Cᴴ * A * C ≤ Cᴴ * B * C := by
  rw [Matrix.le_iff]
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using
    (Matrix.le_iff.mp h).conjTranspose_mul_mul_same C

omit [Fintype ι] in
theorem service_floor (h : Account S F H b r c) :
    b • (Sᴴ * S) + r • (Fᴴ * F) ≤ H + c • (1 : Matrix ι ι ℂ) := by
  obtain ⟨D,B,hd,hb,hc⟩ := h
  have t := (add_le_add (compress hd S) (compress hb F)).trans hc
  simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using t

omit [DecidableEq κ] [DecidableEq τ] in
theorem scalar (h : Service S F H P a) :
    ∃ p : ℂ, Sᴴ * S = p • (1 : Matrix ι ι ℂ) :=
  h.joint _ h.stationary (keeps_effect h.iso h.hermitian h.safe)

theorem cost (h : Service S F H P a) (ha : Account S F H b r c) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ Sᴴ * S = p • (1 : Matrix ι ι ℂ) ∧
      p * b + (1-p) * r ≤ a + c := by
  obtain ⟨z, hz⟩ := scalar h
  obtain ⟨X, hX, hx⟩ := h.ground.2
  have hf : Fᴴ * F = 1 - z • (1 : Matrix ι ι ℂ) := by
    rw [← hz]
    exact eq_sub_of_add_eq' h.iso
  have hs0 := ((posSemidef_conjTranspose_mul_self S).conjTranspose_mul_mul_same X).diag_nonneg
    (i := ())
  have hf0 := ((posSemidef_conjTranspose_mul_self F).conjTranspose_mul_mul_same X).diag_nonneg
    (i := ())
  simp only [hz, hf, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hX, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hs0 hf0
  have hi := Complex.nonneg_iff.mp hs0
  have hj := (Complex.nonneg_iff.mp hf0).1
  simp only [Complex.sub_re, Complex.one_re, sub_nonneg] at hj
  refine ⟨z.re, hi.1, hj, ?_, ?_⟩
  · rw [hz, ← Complex.coe_smul]
    congr 1
    apply Complex.ext <;> simp [hi.2]
  · have t := Matrix.le_iff.mp (compress (service_floor ha) X)
    have k := (Complex.nonneg_iff.mp (t.diag_nonneg (i := ()))).1
    simp only [hz, hf, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc, hx, hX,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Complex.real_smul, Complex.sub_re, Complex.one_re,
      Complex.add_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re] at k
    linarith

theorem blocked (h : Request S F H P a b) (uphill : a < b) : S = 0 := by
  obtain ⟨p, hp, _, he, bound⟩ := cost h.1 h.2
  have hp0 : p = 0 := by nlinarith
  rw [hp0, zero_smul] at he
  exact Matrix.conjTranspose_mul_self_eq_zero.mp he

/-! ## Sharp two-dimensional model

The bit is the plus projection and the incoming energy projects on the
excited basis state. Their commutant consists only of scalars. A returned
copy of the input and a completed copy in separate alternatives achieve
the bound for any prescribed probability. These are amplitudes, not two
simultaneously available copies.
-/

namespace Example

abbrev Q := Matrix Bool Bool ℂ

def energy : Q := of fun i j => if i && j then 1 else 0
def bit : Q := of fun _ _ => 1/2

theorem energy_star : energyᴴ = energy := by
  ext i j
  cases i <;> cases j <;> simp [energy]

theorem excited : energy * energy = energy := by
  ext i j
  cases i <;> cases j <;> simp [energy, Matrix.mul_apply]

theorem ground : Ground energy 0 := by
  constructor
  · have h := (posSemidef_conjTranspose_mul_self energy).nonneg
    rw [energy_star, excited] at h
    rwa [zero_smul]
  · let X : Matrix Bool Unit ℂ := of fun i _ => if i then 0 else 1
    refine ⟨X, ?_, ?_⟩
    · ext i j
      cases i
      cases j
      simp [X, Matrix.mul_apply]
    · ext i j
      cases i <;> simp [energy, X, Matrix.mul_apply]

theorem bit_star : bit.IsHermitian := by
  unfold IsHermitian
  ext i j
  norm_num [bit]

theorem bit_project : bit * bit = bit := by
  ext i j
  norm_num [bit, Matrix.mul_apply, Fintype.sum_bool]

theorem joint : ScalarJoint energy bit := by
  intro A ha hb
  have af := congrFun (congrFun ha false) true
  have at' := congrFun (congrFun ha true) false
  have e := congrFun (congrFun hb false) true
  simp [energy, Matrix.mul_apply] at af at'
  simp [bit, Matrix.mul_apply, af] at e
  refine ⟨A false false, ?_⟩
  ext i j
  cases i <;> cases j <;> simp [af,← at']
  rw [mul_comm] at e
  exact (mul_left_cancel₀ (by norm_num : (2 : ℂ)⁻¹ ≠ 0) e).symm

def route (p : ℝ) : Q := Real.sqrt p • (1 : Q)

theorem probability {p : ℝ} (hp : 0 ≤ p) :
    (route p)ᴴ * route p = p • (1 : Q) := by
  unfold route
  rw [conjTranspose_smul, star_trivial, conjTranspose_one, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, Real.mul_self_sqrt hp]

theorem sharp {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Service (route p) (route (1-p)) energy bit 0 := by
  refine ⟨?_, ?_, bit_star, bit_project, ?_, joint, ground⟩
  · rw [probability hp, probability (sub_nonneg.mpr hp'), ← add_smul,
      add_sub_cancel, one_smul]
  · rw [probability hp, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  · apply of_readout bit_star
    · rw [route, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, bit_project]
    · rw [route, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_sub,
        Matrix.mul_one, bit_project, sub_self, smul_zero]

/-- Sharpness with arbitrary completed and returned energy floors.
The model has a nonconstant Hamiltonian and a nonconstant bit. -/
theorem price_iff {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Account (route p) (route (1-p)) energy b r c ↔ p*b + (1-p)*r ≤ c := by
  constructor
  · intro ha
    obtain ⟨q, _, _, hq, bound⟩ := cost (sharp hp hp') ha
    rw [probability hp] at hq
    have e := congrFun (congrFun hq false) false
    simp [Complex.real_smul] at e
    simpa [e] using bound
  · intro h
    refine ⟨b • (1 : Q), r • (1 : Q), le_rfl, le_rfl, ?_⟩
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, probability hp, probability (sub_nonneg.mpr hp'),
      smul_smul, smul_smul, ← add_smul, mul_comm b, mul_comm r]
    have hE := ground.1
    rw [zero_smul] at hE
    have hu : (p*b + (1-p)*r) • (1 : Q) ≤ c • (1 : Q) := by
      rw [Matrix.le_iff, ← sub_smul]
      exact PosSemidef.one.smul (sub_nonneg.mpr h)
    exact hu.trans (le_add_of_nonneg_left hE)

theorem closed_request (b : ℝ) : Request (route 0) (route (1-0)) energy bit 0 b := by
  exact ⟨sharp le_rfl zero_le_one, (price_iff le_rfl zero_le_one).mpr (by simp)⟩

/-- Completion on exactly the excited input passes the energy and
stationarity tests. If the old answer is the plus bit, this device loses
it on failure. If the answer is the energy bit, the joint commutant grows. -/
theorem unprotected :
    energy ≠ 0 ∧
    energyᴴ * energy + (1-energy)ᴴ * (1-energy) = 1 ∧
    energyᴴ * energy * energy = energy * (energyᴴ * energy) ∧
    Account energy (1-energy) energy 1 0 0 ∧
    ¬ Protect (1-energy) bit ∧ Protect (1-energy) energy ∧
    ¬ ScalarJoint energy energy := by
  have ne : energy ≠ 0 := by
    intro h
    have t := congrFun (congrFun h true) true
    simp [energy] at t
  have iso : energyᴴ * energy + (1-energy)ᴴ * (1-energy) = 1 := by
    rw [conjTranspose_sub, conjTranspose_one, energy_star, excited, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, excited, sub_self, sub_zero,
      add_sub_cancel]
  have ns : ¬ ScalarJoint energy energy := by
    intro h
    obtain ⟨q,hq⟩ := h energy rfl rfl
    have t := congrFun (congrFun hq false) false
    simp [energy] at t
    rw [← t,zero_smul] at hq
    exact ne hq
  refine ⟨ne, iso, ?_, ?_, ?_, ?_, ns⟩
  · rw [energy_star, excited]
  · refine ⟨1,0, by simp, by simp, ?_⟩
    simp [energy_star, excited]
  · intro h
    have h' : energy * bit = bit * energy := by
      simpa [energy_star, excited] using keeps_effect iso bit_star h
    have t := congrFun (congrFun h' false) true
    norm_num [energy, bit, Matrix.mul_apply, Fintype.sum_bool] at t
  · unfold Protect
    rw [Matrix.sub_mul, Matrix.one_mul, excited, sub_self, conjTranspose_zero, Matrix.zero_mul]

end Example
end Retry
