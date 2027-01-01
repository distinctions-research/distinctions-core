module

public import Distinctions.Observer.MotionRankHistory
public import Distinctions.Observer.MotionRankTorque
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# From a physical rotation to motion on all the ranks

The first local coordinate gives the coefficient of the unnormalized
singlet, and the other three coordinates describe the symmetric
matrix. This is a change of linear coordinates for a dimension count.
The lift acts on one rank with arbitrary correlations elsewhere.
-/

noncomputable section
namespace Distinctions.Observer.MotionRank

def compose (U V : Pair) : Pair := fun i j =>
  U i false * V false j + U i true * V true j

def adj (U : Pair) : Pair := fun i j =>
  if i = j then U (!i) (!j) else -U i j

theorem composition (U V ψ : Pair) :
    turn U U (turn V V ψ) = turn (compose U V) (compose U V) ψ := by
  funext i j
  unfold compose turn
  ring

private theorem left_id {U : Pair} (h : det U = 1) :
    compose (adj U) U = fun i j => if i = j then 1 else 0 := by
  unfold det at h
  funext i j
  cases i <;> cases j <;> simp [compose,adj] <;> first | ring1 | linear_combination h

private theorem right_id {U : Pair} (h : det U = 1) :
    compose U (adj U) = fun i j => if i = j then 1 else 0 := by
  unfold det at h
  funext i j
  cases i <;> cases j <;> simp [compose,adj] <;> first | ring1 | linear_combination h

def physical {U : Pair} (h : det U = 1) : Pair ≃ₗ[ℂ] Pair where
  toFun := turn U U
  invFun := turn (adj U) (adj U)
  map_add' ψ φ := by funext i j; simp [turn]; ring
  map_smul' z ψ := by funext i j; simp [turn]; ring
  left_inv ψ := by
    rw [composition,left_id h]
    funext i j
    cases i <;> cases j <;> simp [turn]
  right_inv ψ := by
    rw [composition,right_id h]
    funext i j
    cases i <;> cases j <;> simp [turn]

abbrev Four := Fin 4 → ℂ

def assemble (v : Four) : Pair
  | false, false => v 1
  | false, true => v 2 + v 0
  | true, false => v 2 - v 0
  | true, true => v 3

def splitPair (ψ : Pair) : Four := fun k =>
  if k = 0 then coeff ψ else if k = 1 then ψ false false
  else if k = 2 then (ψ false true + ψ true false)/2 else ψ true true

def basisChange : Four ≃ₗ[ℂ] Pair where
  toFun := assemble
  invFun := splitPair
  map_add' ψ φ := by funext i j; cases i <;> cases j <;> simp [assemble] <;> ring
  map_smul' z ψ := by funext i j; cases i <;> cases j <;> simp [assemble] <;> ring
  left_inv v := by
    funext i
    fin_cases i <;> simp +decide [splitPair,assemble,coeff]
  right_inv ψ := by
    funext i j
    cases i <;> cases j <;> simp +decide [splitPair,assemble,coeff] <;> ring

def onlyZero (v : Four) : Four := fun a => if a = 0 then v a else 0

theorem chart (v : Four) : basisChange (onlyZero v) = sealSpin (basisChange v) := by
  change assemble (onlyZero v) = sealSpin (assemble v)
  funext i j
  cases i <;> cases j <;> simp +decide [onlyZero,assemble,sealSpin,singlet,coeff]

def localTurn {U : Pair} (h : det U = 1) : Four ≃ₗ[ℂ] Four :=
  (basisChange.trans (physical h)).trans basisChange.symm

theorem preserved {U : Pair} (h : det U = 1) (v : Four) :
    onlyZero (localTurn h v) = localTurn h (onlyZero v) := by
  apply basisChange.injective
  rw [chart]
  simp only [localTurn,LinearEquiv.trans_apply,basisChange.apply_symm_apply,chart]
  exact matched h _

end Distinctions.Observer.MotionRank
