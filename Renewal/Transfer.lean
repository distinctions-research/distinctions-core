module

public import ReturnCurrent

@[expose] public section

/-!
# What limits the transfer to a different repair?

At even horizons the whole vector of signed responses is in a ball.
Resolving its component along the seed leaves a smaller ball for all
orthogonal detectors. The detector is fixed before the experiment.
-/
namespace Seed
variable {V : Type}

theorem scale_right (xs : List V) (a b : V → Int) (k : Int) :
    pair xs a (fun i => k*b i) = k*pair xs a b := by
  unfold pair
  simp only [Int.mul_left_comm (a _) k,sum_mul]

theorem norm_scale (xs : List V) (a : V → Int) (k : Int) :
    Q xs (fun i => k*a i) = sq k * Q xs a := by
  simp only [Q,product_sq,sum_mul]

theorem projection (xs : List V) (J T : V → Int) :
    Q xs (fun i => Q xs J * T i - pair xs J T * J i) =
      Q xs J * (Q xs J * Q xs T - sq (pair xs J T)) := by
  rw [Q_sub,norm_scale,norm_scale,scale_right,symmetric xs _ J,scale_right,twice]
  simp only [sq, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem orthogonal {xs : List V} {J K T : V → Int}
    (apart : pair xs K J = 0) (pos : 0 < Q xs J) (small : Q xs T ≤ Q xs J) :
    Q xs J * sq (pair xs K T) ≤ Q xs K * (sq (Q xs J) - sq (pair xs J T)) := by
  have p := cs xs K (fun i => Q xs J * T i - pair xs J T * J i)
  rw [projection,minus_right,scale_right,scale_right,apart,Int.mul_zero,
      Int.sub_zero,product_sq] at p
  have h := Int.mul_le_mul_of_nonneg_left small (Int.le_of_lt pos)
  apply Int.le_of_mul_le_mul_left _ pos
  rw [← Int.mul_assoc]
  apply Int.le_trans p
  rw [Int.mul_left_comm (Q xs J) (Q xs K)]
  apply Int.mul_le_mul_of_nonneg_left _ (Q_nn _ _)
  apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt pos)
  unfold sq
  omega

theorem radius (x y : Int) :
    sq x - sq (2*y+x) = 4 * ((-y)*(x+y)) := by
  rw [polarized,product_sq,show sq 2 = 4 from rfl,Int.mul_assoc 2,Int.neg_mul,
      Int.mul_add,Int.mul_comm y x]
  simp only [sq]
  omega

namespace Network
variable {G : Network V} {u : Trace V} {J K : Flow V} {n : Nat}

/-- In probability units for disjoint channels of rates p and q,
p R_F² ≤ q (-R_E)(1+R_E). -/
theorem transfer (start : G.Carries J (u 0)) (run : G.Runs u (n+n))
    (apart : pair G.bonds K J = 0) (pos : 0 < Q G.bonds J) :
    Q G.bonds J * sq (G.response K u (n+n)) ≤
      Q G.bonds K * (-G.response J u (n+n) *
        (Q G.bonds J + G.response J u (n+n))) := by
  have a := orthogonal apart pos (ball start run)
  have id (W : Flow V) :
      pair G.bonds W (fun e => carry J u (n+n) e + carry J u (n+n) e - J e) =
        2 * G.response W u (n+n) + pair G.bonds W J := by
    rw [minus_right,plus_right,integrated G J]; omega
  rw [id,id,apart,Int.add_zero,self_pair,radius,product_sq,show sq 2 = 4 from rfl,
    Int.mul_left_comm (Q _ J) 4,Int.mul_left_comm (Q _ K) 4] at a
  exact Int.le_of_mul_le_mul_left a (by decide)

/-- Outgoing score on the two actual orientations of each edge. -/
def measured (G : Network V) (K : Flow V) (u : Trace V) (n : Nat) :=
  total (fun t => S G.bonds (fun e => u t e.1 * K e - u t e.2 * K e)) n

theorem measures_response (G : Network V) (K : Flow V) (u : Trace V) (n : Nat) :
    G.measured K u n = G.response K u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold measured response at *
    rw [total,total]
    have p (e : Edge V) : K e * grad (u n) e = u n e.2 * K e - u n e.1 * K e := by
      rw [grad,Int.mul_sub,Int.mul_comm (K e),Int.mul_comm (K e)]
    have q : pair G.bonds K (grad (u n)) =
        S G.bonds (fun e => u n e.2 * K e) - S G.bonds (fun e => u n e.1 * K e) := by
      simp only [pair,p,sum_sub]
    rw [q,sum_sub]
    omega

end Network
end Seed
