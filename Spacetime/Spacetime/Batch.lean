module

public import Std

@[expose] public section

/-!
The environment issues a net color exchange z in {-1,0,1}, conserving
the total number B of items. The controller may exchange complete batches
of h after each observed transaction. Stock x is the first color count.
An unannounced next transaction of either sign must be possible.
-/
namespace Batch

def Safe (B x : Int) : Prop := 1 ≤ x ∧ x < B

def update (h x z : Int) : Int :=
  if x+z = 0 then h else if x+z = h+1 then 1 else x+z

theorem policy {h x z : Int} (hp : 1 ≤ h) (sx : Safe (h+1) x)
    (step : -1 ≤ z ∧ z ≤ 1) :
    0 ≤ x+z ∧ x+z ≤ h+1 ∧ Safe (h+1) (update h x z) ∧
    (update h x z = x+z ∨ update h x z = x+z+h ∨ update h x z = x+z-h) ∧
    update h (update h x z) (-z) = x := by
  unfold update Safe at *
  grind

/-- Below the claimed threshold no net exchange of a whole batch can
return a positive transaction to an interior state except doing nothing. -/
theorem forced {h B x y k : Int} (small : B ≤ h)
    (a : Safe B x) (b : Safe B y) (work : y = x+1+k*h) : y=x+1 := by
  unfold Safe at *
  rcases Int.lt_trichotomy k 0 with neg | zero | pos
  · have := Int.mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (show 0 ≤ h by omega)
    rw [Int.neg_one_mul] at this
    omega
  · rw [zero, Int.zero_mul] at work
    omega
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (show 0 ≤ h by omega)
    rw [Int.one_mul] at this
    omega

/-- It suffices to examine the repeated-positive branch of the policy tree.
Every boundary on that branch must be ready for either sign next. -/
theorem necessary {h B : Int} (x : Nat → Int)
    (safe : ∀ t, Safe B (x t))
    (advance : ∀ t, ∃ k : Int, x (t+1) = x t + 1 + k*h) : h+1 ≤ B := by
  by_cases small : B ≤ h
  · have grow : ∀ t : Nat, x t = x 0 + t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        obtain ⟨k,w⟩ := advance t
        have := forced small (safe t) (safe (t+1)) w
        omega
    have p := safe 0
    have q := safe B.toNat
    have := grow B.toNat
    unfold Safe at p q
    omega
  · omega

#print axioms Batch.policy
#print axioms Batch.necessary
end Batch
