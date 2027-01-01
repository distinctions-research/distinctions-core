module

public import Distinctions.Observer.RefillPolar

@[expose] public section

/-!
# One bit about the singleton port

The report distinguishes ports {0,1} from {2,3}. A known sign
change turns the second pair into the first, so the decoder may
optimize the two conditional experiments independently. The bit
refers to a physical pair of alternatives. The theorem makes no
optimization over different reporting procedures.
-/

noncomputable section
namespace Distinctions.Observer.Refill
open Matrix

variable {L K : Type} [Fintype L] [Fintype K]

theorem kick_self (i : Port) : (kick i)ᴴ = kick i := by
  ext k l
  by_cases h : k = l
  · subst l; simp [kick]
  · simp [kick,diagonal_apply,h,Ne.symm h]

theorem kick_square (i : Port) : kick i * kick i = 1 := by
  unfold kick
  rw [diagonal_mul_diagonal]
  simp

private theorem table :
    kick 2 * kick 0 = kick 2 ∧ kick 2 * kick 1 = kick 3 := by
  constructor <;> unfold kick <;> rw [diagonal_mul_diagonal] <;>
    apply congrArg diagonal <;> funext k <;> fin_cases k <;> norm_num [sign,inside,show (3:Fin 4).val = 3 by rfl]

def corrected (B : L → Box) : L → Box := fun l => B l * kick 2

theorem Complete.rotate {B : L → Box} (h : Complete B) : Complete (corrected B) := by
  have g (l : L) : (corrected B l)ᴴ * corrected B l =
      kick 2 * ((B l)ᴴ * B l) * kick 2 := by
    simp only [Refill.corrected,conjTranspose_mul,kick_self,Matrix.mul_assoc]
  unfold Complete
  simp only [g,← Matrix.sum_mul,← Matrix.mul_sum]
  rw [h,Matrix.mul_one,kick_square]

def secondScore (B : L → Box) : ℝ :=
  (∑ l, (‖(B l * kick 2 * planeProj).trace‖^2 +
    ‖(B l * kick 3 * planeProj).trace‖^2))/8

def withBit (B : L → Box) (C : K → Box) : ℝ := (binaryScore B + secondScore C)/2

theorem align (B : L → Box) : secondScore B = binaryScore (corrected B) := by
  unfold binaryScore corrected secondScore
  simp only [Matrix.mul_assoc (B _) (kick 2),table.1,table.2]

theorem report_score : withBit polar (corrected polar) = (1+1/Real.sqrt 3)/2 := by
  have he : corrected (corrected polar) = polar := by
    funext i
    simp [corrected,Matrix.mul_assoc,kick_square]
  rw [withBit,align,he,polar_score]
  ring

theorem report_optimum :
    IsGreatest {v : ℝ | ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
      (B : I → Box) (C : J → Box), Complete B ∧ Complete C ∧ v = withBit B C}
      ((1+1/Real.sqrt 3)/2) := by
  constructor
  · exact ⟨Bool,Bool,inferInstance,inferInstance,polar,corrected polar,polar_complete,
      polar_complete.rotate,report_score.symm⟩
  · rintro v ⟨I,J,_,_,B,C,hb,hc,rfl⟩
    rw [withBit,align]
    linarith only [paired_upper hb,paired_upper hc.rotate]

end Distinctions.Observer.Refill
