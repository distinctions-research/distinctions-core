module

public import RenewalLaw

@[expose] public section

/-!
# Stopping a symmetric edit walk on a finite cycle

A participating offer uses the dial with probability 4/10 and otherwise
changes the relative index by one in either direction, each with 3/10.
Distance from a fixed reference folds the cycle to 0,...,m. At each
endpoint the two neighbors coincide. The linear operator is
(Hf)(i) = 10 f(i) - 3 f(left i) - 3 f(right i).
The expected distance at the next use solves Hf = 4 distance.
Two independent waiting intervals apply the same transform twice.
-/
namespace TurnWait

set_option maxHeartbeats 1000000

def first (t d u v : Int) := 4*(t+1)*d + 3*(u-v)

def second (t m d u v : Int) :=
  32*(t+1)*(t+1)*d + (39*(t+1)-12*m)*(u-v) +
    12*(t+1)*(d*u-(m-d)*v)

-- Interior identities use u=3^(m-d), v=3^d. Multiplying all neighbor
-- coordinates by 3 avoids integer division.
theorem inside (t m d u v : Int) :
    10*first t d (3*u) (3*v) -
      3*first t (d-1) (9*u) v - 3*first t (d+1) u (9*v) =
        4*(4*(t+1))*d ∧
    10*second t m d (3*u) (3*v) -
      3*second t m (d-1) (9*u) v - 3*second t m (d+1) u (9*v) =
        32*(t+1)*first t d (3*u) (3*v) := by
  unfold first second
  constructor <;> renewal_poly

theorem left (z m : Int) :
    10*first (3*z) 0 (3*z) 1 - 6*first (3*z) 1 z 3 = 0 ∧
    10*second (3*z) m 0 (3*z) 1 - 6*second (3*z) m 1 z 3 =
      32*(3*z+1)*first (3*z) 0 (3*z) 1 := by
  unfold first second
  constructor <;> renewal_poly

theorem right (z m : Int) :
    10*first (3*z) m 1 (3*z) - 6*first (3*z) (m-1) 3 z =
      4*(4*(3*z+1))*m ∧
    10*second (3*z) m m 1 (3*z) - 6*second (3*z) m (m-1) 3 z =
      32*(3*z+1)*first (3*z) m 1 (3*z) := by
  unfold first second
  constructor <;> renewal_poly

def A (m d : Nat) : Int := first (3^m) d (3^(m-d)) (3^d)
def B (m d : Nat) : Int := second (3^m) m d (3^(m-d)) (3^d)
def lower (_m d : Nat) := if d = 0 then 1 else d-1
def upper (m d : Nat) := if d = m then m-1 else d+1
def H (m : Nat) (f : Nat → Int) (d : Nat) :=
  10*f d - 3*f (lower m d) - 3*f (upper m d)

theorem recurrence (m d : Nat) (pos : 0 < m) (valid : d ≤ m) :
    H m (A m) d = 4*(4*((3:Int)^m+1))*d ∧
    H m (B m) d = 32*((3:Int)^m+1)*A m d := by
  have l : (3:Int)^m = 3*3^(m-1) := by
    conv => lhs; rw [show m = m-1+1 by omega, Int.pow_succ, Int.mul_comm]
  unfold H A B lower upper
  by_cases i : d=0
  · subst d
    simp only [ite_true,ite_eq_right (show ¬0=m by omega),Nat.sub_zero,Nat.zero_add,
      Int.natCast_zero,Int.natCast_one,Int.pow_zero,show (3:Int)^1=3 by decide,l,Int.mul_zero]
    have a := left (3^(m-1)) m
    omega
  by_cases j : d=m
  · subst d
    simp only [ite_eq_right i,ite_true,Nat.sub_self,
      show m-(m-1)=1 by omega, Int.pow_zero,show (3:Int)^1=3 by decide,l]
    rw [show ((m-1:Nat):Int) = (m:Int)-1 by omega]
    have a := right (3^(m-1)) m
    omega
  · simp only [ite_eq_right i,ite_eq_right j]
    let u : Int := 3^(m-(d+1))
    let v : Int := 3^(d-1)
    have a : (3:Int)^(m-d)=3*u := by
      unfold u; rw [show m-d=m-(d+1)+1 by omega,Int.pow_succ,Int.mul_comm]
    have b : (3:Int)^d=3*v := by
      unfold v; conv => lhs; rw [show d=d-1+1 by omega,Int.pow_succ,Int.mul_comm]
    have c : (3:Int)^(m-(d-1))=9*u := by
      rw [show m-(d-1)=m-d+1 by omega,Int.pow_succ,a]
      omega
    have e : (3:Int)^(d+1)=9*v := by rw [Int.pow_succ,b]; omega
    rw [a,b,c,e,show ((d-1:Nat):Int) = (d:Int)-1 by omega,
      show ((d+1:Nat):Int) = (d:Int)+1 by omega]
    exact inside (3^m) m d u v

end TurnWait
