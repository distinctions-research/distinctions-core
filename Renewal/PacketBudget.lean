module

public import PacketMass
public import RenewalWindow

@[expose] public section

/-!
# A finite certificate for a whole sequence of observations

The multiplier estimate is analytical. This file proves the exact
normalization and power counting that turn the estimate into a bound.
-/
namespace Window
open Packet

def endTime (m : Int) := delay m (2*sq m)
def packetWidth (m : Int) := (width m).toNat

theorem spanBudget {m : Int} (a : 4 ≤ m) :
    0 ≤ endTime m ∧ endTime m * cube m ≤ cube (width m) := by
  obtain ⟨_,p,q,r⟩ := large a
  have z : 0 ≤ cube m := by omega
  have y : 0 ≤ sq m := by omega
  have h := Int.mul_le_mul_of_nonneg_right
    (show cells m - 1 ≤ 16*radiusBase m by unfold cells;omega)
    (show 0 ≤ 2*(2*sq m) by omega)
  have s := Int.mul_le_mul_of_nonneg_right h z
  constructor
  · exact Int.mul_nonneg (by have := (enough a).1; omega) (by omega)
  · refine Int.le_trans s ?_
    have e : 16*radiusBase m * (2*(2*sq m)) * cube m = cube (width m) := by
      rw [show (16:Int)=4*4 by decide,← Int.mul_assoc 2 2,show (2:Int)*2=4 by decide]
      unfold width radiusBase cube sq
      ac_rfl
    rw [e]; exact Int.le_refl _

theorem match_width {m : Int} (a : 4 ≤ m) :
    (packetWidth m : Int) = width m ∧ 0 < width m ∧ width m % 2 = 0 := by
  obtain ⟨_,p,q,r⟩ := large a
  unfold packetWidth width
  omega

theorem control (w : Nat) (e : (w:Int)%2=0) (h : 0 < (w:Int)) :
    4*total (energy w) (4*w) * Seed.sq (cube w) ≤ 160*normSq w := by
  have l := lower w e
  have g : (w:Int)*((w:Int)*Seed.sq (cube w)) =
      Seed.sq ((w:Int)*(w*(w*w))) := by unfold cube sq Seed.sq;ac_rfl
  rw [← g,show (2:Int)*w*normSq w = (w:Int)*(2*normSq w) by ac_rfl] at l
  have k := Int.le_of_mul_le_mul_left l h
  rw [norm_squared,Int.mul_assoc,Int.mul_assoc (20:Int)]
  omega


theorem finite_bound {m : Int} (a : 4 ≤ m) :
    let w := packetWidth m
    4*total (energy w) (4*w)*Seed.sq (endTime m)*Seed.sq (cube m)
      ≤ 160*normSq w := by
  obtain ⟨e,h,f⟩ := match_width a
  have r := control (packetWidth m) (by omega) (by omega)
  rw [e] at r
  obtain ⟨b,t⟩ := spanBudget a
  have c : 0 ≤ cube m := by unfold width at h;omega
  have g := Int.mul_nonneg b c
  have d := Int.mul_le_mul_of_nonneg_left t g
  have j := Int.mul_le_mul_of_nonneg_right t (Int.le_trans g t)
  have k : Seed.sq (endTime m*cube m) ≤ Seed.sq (cube (width m)) := Int.le_trans d j
  rw [Seed.product_sq] at k
  dsimp only
  rw [Int.mul_assoc]
  apply Int.le_trans _ r
  exact Int.mul_le_mul_of_nonneg_left k (by rw [norm_squared];omega)

end Window
