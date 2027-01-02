module

public import Std

@[expose] public section

namespace Distinctions.C20

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_tail (k : Nat) (f : Nat → Nat) :
    total (k+1) f = f 0 + total k (fun i => f (i+1)) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, ih, Nat.add_assoc]
    rfl

def one (j : Nat) := if j = 0 then 1 else 0

def trip (f : Nat → Nat) : Nat → Nat
  | 0 => f 1
  | j+1 => f j + f (j+1) + f (j+2)

def a : Nat → Nat → Nat
  | 0 => one
  | r+1 => trip (a r)

def b : Nat → Nat → Nat
  | 0 => one
  | s+1 => fun j => b s j + trip (b s) j

theorem finite (r j : Nat) (h : r < j) : a r j = 0 := by
  induction r generalizing j with
  | zero => simp [a, one, show j ≠ 0 by omega]
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [a, trip, ih j (by omega), ih (j+1) (by omega), ih (j+2) (by omega)]

def dot (k : Nat) (f g : Nat → Nat) := total (k+1) (fun i => f i * g i)

theorem dot_extend (k : Nat) (f g : Nat → Nat) :
    dot (k+1) f g = dot k f g + f (k+1) * g (k+1) := by
  rfl

theorem dot_add (k : Nat) (f g h : Nat → Nat) :
    dot k f (fun i => g i + h i) = dot k f g + dot k f h := by
  induction k with
  | zero => simp [dot,total,Nat.mul_add]
  | succ k ih =>
    rw [dot_extend, dot_extend k f g, dot_extend k f h, ih, Nat.mul_add]
    omega

theorem flux (k : Nat) (f g : Nat → Nat) :
    dot k (trip f) g + f k * g (k+1) = dot k f (trip g) + f (k+1) * g k := by
  induction k with
  | zero => simp [dot,total,trip,Nat.add_comm]
  | succ k ih =>
    rw [dot_extend,dot_extend k f (trip g),trip,trip]
    simp only [Nat.mul_add,Nat.add_mul,Nat.add_assoc,show (1:Nat) + 1 = 2 by rfl]
    omega

theorem adjoint (r : Nat) (g : Nat → Nat) :
    dot r (a r) (trip g) = dot (r+1) (a (r+1)) g := by
  have h := flux (r+1) (a r) g
  rw [dot_extend r (a r) (trip g), finite r (r+1) (by omega),
      finite r (r+2) (by omega)] at h
  rw [a]
  simp only [Nat.zero_mul,Nat.add_zero] at h
  exact h.symm

def c (r s : Nat) := dot r (a r) (b s)

theorem dot_one (f : Nat → Nat) (n : Nat) : dot n f one = f 0 := by
  induction n with
  | zero => simp [dot,total,one]
  | succ k ih => rw [dot_extend,ih]; simp [one]

theorem c_right (r : Nat) : c r 0 = a r 0 := dot_one (a r) r
theorem c_left (s : Nat) : c 0 s = b s 0 := by
  simp [c,dot,total,a,one]

theorem convolution (r s : Nat) : c r (s+1) = c r s + c (r+1) s := by
  unfold c
  rw [b,dot_add,adjoint]

-- A run of r forced triplets followed by k unrestricted sites.
-- Sort the latter by the first singlet, including the all-triplet term.
theorem run (k r : Nat) :
    total k (fun i => c (r+i) (k-1-i)) + a (r+k) 0 = c r k := by
  induction k generalizing r with
  | zero => simp [total,c_right]
  | succ k ih =>
    rw [total_tail,convolution,← ih (r+1)]
    simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.add_assoc, Nat.sub_zero]
    have e : (fun i => c (r+(i+1)) (k-(i+1))) =
             (fun i => c (r+(1+i)) (k-1-i)) := by
      funext i
      rw [Nat.sub_sub,Nat.add_comm 1 i]
    rw [e, Nat.add_comm k 1]

theorem run_count (k : Nat) :
    total k (fun i => c (1+i) (k-1-i)) + a (1+k) 0 = b (k+1) 0 - b k 0 := by
  have h := convolution 0 k
  rw [c_left, c_left] at h
  rw [run,h,Nat.add_sub_cancel_left]

#print axioms total_tail
#print axioms finite
#print axioms dot_extend
#print axioms dot_add
#print axioms flux
#print axioms adjoint
#print axioms dot_one
#print axioms c_right
#print axioms c_left
#print axioms convolution
#print axioms run
#print axioms run_count
end Distinctions.C20

namespace Distinctions.C20
def mixed : Nat → Nat → Nat → Nat
  | 0, s => b s
  | r+1, s => trip (mixed r s)

theorem mixed_zero (r : Nat) : mixed r 0 = a r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [mixed, ih, a]

theorem mixed_step (r s : Nat) :
    mixed r (s+1) = fun j => mixed r s j + mixed (r+1) s j := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [mixed, ih]
    funext j
    change trip (fun i => mixed r s i + mixed (r+1) s i) j =
      trip (mixed r s) j + trip (mixed (r+1) s) j
    cases j with
    | zero => rfl
    | succ j => simp only [trip]; omega

theorem scalar (r s : Nat) : c r s = mixed r s 0 := by
  induction s generalizing r with
  | zero => rw [c_right, mixed_zero]
  | succ s ih => rw [convolution, mixed_step, ih r, ih (r+1)]

#print axioms mixed_zero
#print axioms mixed_step
#print axioms scalar
end Distinctions.C20

namespace Distinctions.C20
theorem total_plus (k : Nat) (f g : Nat → Nat) :
    total k (fun i => f i + g i) = total k f + total k g := by
  induction k with
  | zero => simp [total]
  | succ k ih => simp only [total,ih]; omega

def weighted (r k : Nat) :=
  total k (fun i => (i+1) * c (r+i) (k-1-i)) + (k+1) * a (r+k) 0

theorem weighted_step (r k : Nat) :
    weighted r (k+1) = c r (k+1) + weighted (r+1) k := by
  unfold weighted
  rw [← run (k+1) r,total_tail,total_tail]
  have e : (fun i => (i+1+1) * c (r+(i+1)) (k+1-1-(i+1))) =
      (fun i => c (r+(i+1)) (k+1-1-(i+1)) + (i+1) * c (r+1+i) (k-1-i)) := by
    funext i
    have e₁ : r+(i+1) = r+1+i := by omega
    have e₂ : k+1-1-(i+1) = k-1-i := by omega
    rw [e₁,e₂,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  rw [e,total_plus,show r+(k+1)=r+1+k by omega]
  simp only [Nat.succ_mul]
  omega

theorem transfer (r k : Nat) :
    weighted r k + a (r+k+1) 0 = c r (k+1) := by
  induction k generalizing r with
  | zero => simp [weighted, total, convolution, c_right]
  | succ k ih =>
    rw [weighted_step, convolution r (k+1), Nat.add_assoc, show r+(k+1) = r+1+k by omega, ih]

theorem transfer_count (k : Nat) :
    weighted 1 k = b (k+2) 0 - b (k+1) 0 - a (k+2) 0 := by
  have h := convolution 0 (k+1)
  rw [c_left, c_left] at h
  rw [h, Nat.add_sub_cancel_left, ← transfer, Nat.add_comm 1 k, Nat.add_sub_cancel]

#print axioms total_plus
#print axioms weighted_step
#print axioms transfer
#print axioms transfer_count
end Distinctions.C20
