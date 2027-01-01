module

public import PacketBudget

@[expose] public section

/-!
# Repeated readouts without independent-trial assumptions

The physical application uses states including a stopped failure flag.
Close x y d means Euclidean distance at most d units of amplitude.
The same proof applies to a coherent recording or a projected flag.
The one-step estimate on the ideal packet is analytical.
-/
namespace Window

structure Trial (X : Type) where
  close : X → X → Nat → Prop
  refl : ∀ x, close x x 0
  triangle : ∀ {x y z p q}, close x y p → close y z q → close x z (p+q)
  walk : Nat → X → X
  test : Nat → X → X
  stable : ∀ j x y d, close x y d → close (walk j x) (walk j y) d
  read : ∀ j x y d, close x y d → close (test j x) (test j y) d
  ideal : Nat → X
  exactRead : ∀ j, test j (ideal (j+1)) = ideal (j+1)
  cost : Nat
  translation : ∀ j, close (walk j (ideal j)) (ideal (j+1)) cost

namespace Trial
variable {X : Type} (r : Trial X)
def observed : Nat → X
  | 0 => r.ideal 0
  | j+1 => r.test j (r.walk j (observed j))

theorem hybrid (j : Nat) :
    r.close (r.observed j) (r.ideal j) (j*r.cost) := by
  induction j with
  | zero => rw [Nat.zero_mul];exact r.refl _
  | succ j ih =>
    have q := r.triangle (r.stable j _ _ _ ih) (r.translation j)
    have a := r.read j _ _ _ q
    rw [r.exactRead] at a
    rw [observed,Nat.succ_mul]
    exact a
end Trial

theorem accumulated {m : Int} (a : 4 ≤ m) :
    (2*sq m).toNat * (2*(cells m-1)).toNat = (endTime m).toNat := by
  obtain ⟨t,_,_⟩ := enough a
  have h := (large a).square
  unfold endTime delay
  rw [show (cells m-1)*(2*(2*sq m)) = 2*sq m * (2*(cells m-1)) by ac_rfl]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (Int.mul_nonneg (by omega) (by omega))]

theorem positive_norm {m : Int} (a : 4 ≤ m) : 0 < Packet.normSq (packetWidth m) := by
  obtain ⟨e,h,f⟩ := match_width a
  have hw : 0 < (packetWidth m : Int) := by omega
  have k := Packet.lower (packetWidth m) (by omega)
  have p := Int.mul_pos hw (Int.mul_pos hw (Int.mul_pos hw hw))
  have y := Int.lt_of_lt_of_le (Int.mul_pos p p) k
  apply Classical.byContradiction
  intro bad
  have z := Int.le_of_not_gt bad
  have g := Int.mul_le_mul_of_nonneg_left z (show 0 ≤ 2*(packetWidth m : Int) by omega)
  omega

/-- Convert the squared amplitude estimate, written as a ratio of
nonnegative integers, to the final probability budget. -/
theorem failure {m p d : Int} (a : 4 ≤ m) (hd : 0 < d)
    (estimate : p * Packet.normSq (packetWidth m) ≤
       d * (4*Packet.total (Packet.energy (packetWidth m)) (4*packetWidth m)*
       Seed.sq (endTime m))) :
    p * Seed.sq (cube m) ≤ d * 160 := by
  have y := Int.mul_le_mul_of_nonneg_right estimate (Seed.sq_nn (cube m))
  have h := Int.mul_le_mul_of_nonneg_left (finite_bound a) (Int.le_of_lt hd)
  rw [Int.mul_assoc d] at y
  have b := Int.le_trans y h
  rw [← Int.mul_assoc d,Int.mul_right_comm p] at b
  exact Int.le_of_mul_le_mul_right b (positive_norm a)
end Window
