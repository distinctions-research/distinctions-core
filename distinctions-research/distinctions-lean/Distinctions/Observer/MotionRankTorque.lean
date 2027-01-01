module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Matching the two rotations

Work in the physical two-spin basis. The antisymmetric vector is
unnormalized throughout, so its coordinate functional carries a half.
No spatial axes are measured. The two rotations act separately on the
two spin indices.
-/

noncomputable section
namespace Distinctions.Observer.MotionRank

abbrev Pair := Bool → Bool → ℂ

def singlet : Pair := fun i j => if i = j then 0 else if i then -1 else 1

def det (U : Pair) := U false false * U true true - U false true * U true false

def turn (U V ψ : Pair) : Pair := fun i j =>
  U i false * (V j false * ψ false false + V j true * ψ false true) +
  U i true * (V j false * ψ true false + V j true * ψ true true)

def coeff (ψ : Pair) : ℂ := (ψ false true - ψ true false)/2

def sealSpin (ψ : Pair) : Pair := coeff ψ • singlet

theorem singlet_coord (z : ℂ) : coeff (z • singlet) = z := by
  simp [coeff,singlet]

theorem seal_iff (ψ : Pair) : sealSpin ψ = ψ ↔ ∃ z : ℂ, ψ = z • singlet := by
  constructor
  · exact fun h => ⟨_,h.symm⟩
  · rintro ⟨z,rfl⟩
    rw [sealSpin,singlet_coord]

theorem on_singlet (U V : Pair) (i j : Bool) :
    turn U V singlet i j = U i false * V j true - U i true * V j false := by
  simp [turn,singlet]
  ring

/-- A determinant-one disturbance fixes the responding matrix
up to the scalar carried by the restored line. For unitary inputs,
norm preservation makes this scalar a phase. -/
theorem matching {U : Pair} (h : det U = 1) (V : Pair) (z : ℂ) :
    turn U V singlet = z • singlet ↔ V = z • U := by
  unfold det at h
  constructor
  · intro he
    have eq (i j : Bool) := congrFun (congrFun he i) j
    have a := eq false false
    have b := eq false true
    have c := eq true false
    have d := eq true true
    rw [on_singlet] at a b c d
    simp [singlet] at a b c d
    funext i j
    simp only [Pi.smul_apply,smul_eq_mul]
    cases i <;> cases j
    · linear_combination U true false * a - U false false * c - V false false * h
    · linear_combination U true true * a - U false true * c - V false true * h
    · linear_combination U true false * b - U false false * d - V true false * h
    · linear_combination U true true * b - U false true * d - V true true * h
  · rintro rfl
    funext i j
    rw [on_singlet]
    cases i <;> cases j <;> simp [singlet]
    · ring
    · linear_combination z * h
    · linear_combination -z * h
    · ring

theorem matched_coord {U : Pair} (h : det U = 1) (ψ : Pair) :
    coeff (turn U U ψ) = coeff ψ := by
  unfold det at h
  unfold coeff turn
  linear_combination ((ψ false true - ψ true false) / 2) * h

/-- Equal rotations preserve both sectors. This commutation statement
includes superpositions of singlet and triplet. -/
theorem matched {U : Pair} (h : det U = 1) (ψ : Pair) :
    sealSpin (turn U U ψ) = turn U U (sealSpin ψ) := by
  have hf : turn U U singlet = singlet := by
    simpa using (matching h U 1).mpr (by simp)
  rw [sealSpin,matched_coord h,sealSpin]
  calc
    _ = coeff ψ • turn U U singlet := by rw [hf]
    _ = _ := by funext i j; simp [turn]; ring

end Distinctions.Observer.MotionRank
