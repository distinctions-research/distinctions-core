module

public import RenewalLaw

@[expose] public section

/-!
# Best balanced readout on one reversible revision cycle

At separation k in the cyclic order of the m positive marks,
the clockwise distance is k plus the number of intervening negative
marks. Each negative mark is crossed exactly k times over all
m starts. A convex distance kernel therefore favors clustering.
The statement uses integer kernel values after a common scaling.
-/
namespace ArcOptimal
open Seed

def convex (f : Nat → Int) : Prop :=
  ∀ i, f (i+1)-f i ≤ f (i+2)-f (i+1)

theorem slopes {f : Nat → Int} (c : convex f) (i j : Nat) (le : i ≤ j) :
    f (i+1)-f i ≤ f (j+1)-f j := by
  induction j with
  | zero =>
    rw [show i=0 by omega]
    omega
  | succ j ih =>
    by_cases h : i ≤ j
    · exact Int.le_trans (ih h) (c j)
    · rw [show i=j+1 by omega]; omega

theorem upper_sum {f : Nat → Int} (c : convex f) (i n j : Nat) (le : i+n ≤ j) :
    f (i+n) - f i ≤ (n:Int)*(f (j+1)-f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (by omega)
    have d := slopes c (i+n) j (by omega)
    rw [← Nat.add_assoc,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem lower_sum {f : Nat → Int} (c : convex f) (j n : Nat) :
    (n:Int)*(f (j+1)-f j) ≤ f (j+n) - f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have d := slopes c j (j+n) (by omega)
    rw [← Nat.add_assoc,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem chord {f : Nat → Int} (c : convex f) (k a m : Nat) (le : a ≤ m) :
    (m:Int)*f (k+a) ≤ ((m:Int)-a)*f k + a*f (k+m) := by
  have s := Int.mul_le_mul_of_nonneg_left (upper_sum c k a (k+a) (by omega))
    (show 0 ≤ (m:Int)-a by omega)
  have t := Int.mul_le_mul_of_nonneg_left (lower_sum c (k+a) (m-a))
    (show 0 ≤ (a:Int) by omega)
  rw [show k+a+(m-a)=k+m by omega,show ((m-a:Nat):Int)=(m:Int)-a by omega] at t
  rw [← Int.mul_assoc,Int.mul_comm ((m:Int)-a) (a:Int),Int.mul_assoc] at s
  have p := Int.le_trans s t
  simp only [Int.mul_sub,Int.sub_mul] at p ⊢
  omega

theorem clustered {f : Nat → Int} (c : convex f) (k m : Nat)
    {I : Type} (starts : List I) (extra : I → Nat)
    (size : starts.length = m) (valid : ∀ x ∈ starts, extra x ≤ m)
    (total_extra : S starts (fun x => (extra x : Int)) = (m:Int)*k) (pos : 0<m) :
    S starts (fun x => f (k+extra x)) ≤ ((m:Int)-k)*f k + k*f (k+m) := by
  have h := sum_le starts (f := fun x => (m:Int)*f (k+extra x))
    (g := fun x => (m:Int)*f k+ (f (k+m)-f k)*extra x) (by
      intro x hx
      have t := chord c k (extra x) m (valid x hx)
      rw [Int.sub_mul] at t ⊢
      rw [Int.mul_comm (f k),Int.mul_comm (f (k+m))]
      omega)
  rw [sum_mul,sum_add,sum_const,size,sum_mul,total_extra] at h
  have eq : (m:Int)*((m:Int)*f k)+(f (k+m)-f k)*((m:Int)*k) =
      (m:Int)*(((m:Int)-k)*f k+k*f (k+m)) := by renewal_poly
  rw [eq] at h
  exact Int.le_of_mul_le_mul_left h (by omega)

/-- For the walk with use probability 2/5, the infinite-line kernels
for one and two waits are 3^(-k)/2 and (4k+5) 3^(-k)/16.
Clear the common power and denominator in the second differences. -/
theorem kernels (k : Nat) :
    (0:Int) < 9-2*3+1 ∧
    0 < 9*(4*(k:Int)+5) - 2*3*(4*((k:Int)+1)+5) + (4*((k:Int)+2)+5) := by
  omega

/-- Summing the distances in k successive gaps over all cyclic
starts counts each gap k times. -/
def span {I : Type} (next : I → I) (gap : I → Int) : Nat → I → Int
  | 0, _ => 0
  | k+1, i => gap i + span next gap k (next i)

theorem gap_sum {I : Type} (xs : List I) (next : I → I) (gap : I → Int)
    (inv : ∀ f, S xs (fun x => f (next x)) = S xs f) (k : Nat) :
    S xs (span next gap k) = S xs gap * k := by
  induction k with
  | zero => simp [span,sum_const]
  | succ k ih =>
    rw [show span next gap (k+1) = fun x => gap x + span next gap k (next x) by rfl,
      sum_add,inv,ih,Int.natCast_succ,Int.mul_add,Int.mul_one,Int.add_comm]

end ArcOptimal
