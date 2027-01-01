module

public import Distinctions.Observer.MotionRankLift

@[expose] public section

/-!
# Rotating a selected pair in a correlated array

Update one tensor coordinate while keeping the others fixed.
The local commutation with the singlet projector then implies
preservation at every rank, as required by the history theorem.
-/

noncomputable section
namespace Distinctions.Observer.MotionRank

variable {I : Type} [DecidableEq I]

def slice (i : I) (ψ : Spin I) (w : Label I) : Four :=
  fun a => ψ (Function.update w i a)

def applyPair (i : I) (T : Four ≃ₗ[ℂ] Four) (ψ : Spin I) : Spin I :=
  fun w => T (slice i ψ w) (w i)

theorem slice_pair (i : I) (T : Four ≃ₗ[ℂ] Four) (ψ : Spin I) (w : Label I) :
    slice i (applyPair i T ψ) w = T (slice i ψ w) := by
  funext a
  simp [slice,applyPair]
  have he : slice i ψ (Function.update w i a) = slice i ψ w := by
    funext b
    simp [slice,Function.update_idem]
  rw [he]

def onRank (i : I) (T : Four ≃ₗ[ℂ] Four) : Spin I ≃ₗ[ℂ] Spin I where
  toFun := applyPair i T
  invFun := applyPair i T.symm
  map_add' ψ φ := by
    funext w
    have he : slice i (ψ + φ) w = slice i ψ w + slice i φ w := rfl
    simp [applyPair,he]
  map_smul' c ψ := by
    funext w
    have he : slice i (c • ψ) w = c • slice i ψ w := rfl
    simp [applyPair,he]
  left_inv ψ := by
    funext w
    change T.symm (slice i (applyPair i T ψ) w) (w i) = ψ w
    rw [slice_pair,T.symm_apply_apply]
    simp [slice]
  right_inv ψ := by
    funext w
    change T (slice i (applyPair i T.symm ψ) w) (w i) = ψ w
    rw [slice_pair,T.apply_symm_apply]
    simp [slice]

theorem respects {U : Pair} (h : det U = 1) (i j : I) (ψ : Spin I) :
    project j (onRank i (localTurn h) ψ) = onRank i (localTurn h) (project j ψ) := by
  funext w
  change project j (applyPair i (localTurn h) ψ) w = localTurn h (slice i (project j ψ) w) (w i)
  by_cases hj : j = i
  · subst j
    have he : slice i (project i ψ) w = onlyZero (slice i ψ w) := by
      funext a
      simp [slice,project,onlyZero]
    rw [he,← preserved]
    rfl
  by_cases hw : w j = 0
  · have he : slice i (project j ψ) w = slice i ψ w := by
      funext a
      simp [slice,project,Function.update_of_ne hj,hw]
    rw [he]
    simp [project,hw,applyPair]
  · have he : slice i (project j ψ) w = 0 := by
      funext a
      simp [slice,project,Function.update_of_ne hj,hw]
    rw [he]
    simp [project,hw]

/-- A concrete instance of the allowed motion, built from the
same determinant-one matrix acting on both physical spins. -/
def rotation {U : Pair} (h : det U = 1) (i : I) : Motion I :=
  ⟨onRank i (localTurn h),respects h i⟩

end Distinctions.Observer.MotionRank
