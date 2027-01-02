module

public import Spacetime.WorkerRetry

/-!
# Reversing the five workers

Reverse all four bond bits and all five spin bits. The pivot number is
reflected and the two kinds of move are preserved. The old answer at
the central pivot remains unchanged. This transfers a joint-commutant
certificate between opposite loads. At equal loads the reflection itself
is a non-scalar element of the joint commutant.
-/

@[expose] public section
namespace Workers.Mirror
open Matrix Retry

/-- The two reversal tables in the original indexing. -/
def rev (i : Site) : Site :=
  let p := [5,4,2,3,1,0][i.val / 10]?.getD 0
  let q := [9,8,6,3,7,5,2,4,1,0][i.val % 10]?.getD 0
  ⟨(10*p+q) % 60, Nat.mod_lt _ (by decide)⟩

def pivot (k : Letter) : Letter :=
  ⟨2*(2 - k.val/2) + k.val%2, by omega⟩

set_option maxHeartbeats 3000000 in
theorem reversed_bits : ∀ i : Site,
    (∀ j : Fin 4, (word (rev i)).testBit j.val = (word i).testBit (3-j.val)) ∧
    (∀ j : Fin 5, (spin (rev i)).testBit j.val = (spin i).testBit (4-j.val)) := by
  decide +kernel

theorem twice : ∀ i, rev (rev i) = i := by decide +kernel
theorem pivot_twice : ∀ k, pivot (pivot k) = k := by decide +kernel
theorem answer : ∀ i, changes (rev i) = changes i := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem rev_step : ∀ k i, step (pivot k) (rev i) = rev (step k i) := by decide +kernel

theorem loads (a b : ℤ) (i : Site) : bias a b (rev i) = bias b a i := by
  have e : sign (rev i) 0 = sign i 4 ∧ sign (rev i) 4 = sign i 0 :=
    (by decide +kernel : ∀ i, sign (rev i) 0 = sign i 4 ∧ sign (rev i) 4 = sign i 0) i
  rw [bias,bias,e.1,e.2,add_comm]

theorem rev_eq (i j : Site) : rev i = rev j ↔ i = j :=
  (show Function.Involutive rev from twice).injective.eq_iff

theorem rev_integerH (a b : ℤ) (i j : Site) :
    integerH a b (rev i) (rev j) = integerH b a i j := by
  simp only [integerH, of_apply, loads, rev_eq]
  congr 2
  symm
  refine Fintype.sum_equiv (Function.Involutive.toPerm pivot (show Function.Involutive pivot from pivot_twice)) _ _ ?_
  intro k
  simp only [Function.Involutive.coe_toPerm,rev_step,rev_eq]

noncomputable section

def pull (M : Sq) : Sq := of fun i j => M (rev i) (rev j)

theorem pull_H (a b : ℤ) : pull (H a b) = H b a := by
  ext i j
  simp only [pull, H, of_apply, Matrix.smul_apply, Matrix.map_apply,rev_integerH]

theorem pull_bit : pull bit = bit := by
  ext i j
  simp only [pull,bit,label,of_apply,diagonal_apply,rev_eq,answer]

theorem pull_twice (M : Sq) : pull (pull M) = M := by
  ext i j
  simp only [pull,of_apply,twice]

theorem pull_mul (M N : Sq) : pull (M*N) = pull M * pull N := by
  ext i j
  simp only [pull, of_apply, Matrix.mul_apply]
  symm
  exact Fintype.sum_equiv (Function.Involutive.toPerm _ twice) _ _ (fun _ => rfl)

theorem pull_scalar (p : ℂ) : pull (p • (1 : Sq)) = p • (1 : Sq) := by
  ext i j
  simp only [pull, of_apply, Matrix.smul_apply,Matrix.one_apply,rev_eq]

theorem reverse_joint (a b : ℤ) (h : ScalarJoint (H a b) bit) : ScalarJoint (H b a) bit := by
  intro A hA pA
  have e := congrArg pull hA
  have r := congrArg pull pA
  rw [pull_mul,pull_mul,pull_H] at e
  rw [pull_mul,pull_mul,pull_bit] at r
  obtain ⟨p,hp⟩ := h _ e r
  exact ⟨p,by rw [← pull_twice A, hp, pull_scalar]⟩

def mirror : Sq := of fun i j => if rev i = j then 1 else 0

theorem commutes (M : Sq) (h : pull M = M) : mirror * M = M * mirror := by
  ext i j
  have e : M (rev i) j = M i (rev j) := by
    simpa only [pull,of_apply,twice] using congrArg (fun A : Sq => A i (rev j)) h
  have cond (k : Site) : rev k = j ↔ k = rev j := by rw [← rev_eq k (rev j),twice]
  simp only [Matrix.mul_apply, mirror, of_apply, cond, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact e

theorem equal_loads (a : ℤ) : ¬ ScalarJoint (H a a) bit := by
  intro h
  obtain ⟨p,hp⟩ := h mirror (commutes _ (pull_H a a)) (commutes _ pull_bit)
  have bad := congrArg (fun M : Sq => M 0 59) hp
  have e : rev 0 = 59 := by decide +kernel
  simp [mirror,e] at bad

end
end Workers.Mirror
