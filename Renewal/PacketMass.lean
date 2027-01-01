module

public import BoxPacket
public import Flux

@[expose] public section

/-!
# Normalization of the real two-direction preparation

The even sites carry exactly half of the packet's total mass before
the amplitude is squared. This controls its norm after interference.
-/
namespace Packet

def mask (k : Int) : Int := if k%2 = 0 then 2 else 0
def amount (f : Int → Int) (n : Nat) (t : Int) :=
  total (fun k => mask k * f (k-t)) n

theorem total_add (f g : Int → Int) (n : Nat) :
    total (fun k => f k + g k) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,total,ih];omega

theorem tally (n w : Nat) (t : Int) (h : 0 ≤ t) :
    amount (rect w) n t =
    2 * ((t + cut w (n-t) + 1)/2 - (t+1)/2) := by
  unfold amount
  induction n with
  | zero =>
    have k : cut w (↑(0:Nat)-t) = 0 := by unfold cut;omega
    rw [total,k];omega
  | succ n ih =>
    rw [total,ih,Int.natCast_succ,show (n:Int)+1-t=n-t+1 by omega,piece]
    by_cases m : 0 ≤ (n:Int)-t ∧ (n:Int)-t < w
    · have e : cut w (n-t) = n-t := by unfold cut;omega
      rw [e,rect,ite_eq_left m]
      unfold mask;split <;> omega
    · rw [rect,ite_eq_right m];simp

def HasMass (f : Int → Int) (size value : Int) :=
  ∀ (n : Nat) (t : Int), 0 ≤ t → t+size ≤ n → amount f n t = value

theorem start (w : Nat) (e : (w:Int)%2=0) : HasMass (rect w) w w := by
  intro n t h g
  rw [tally n w t h,show cut w (n-t)=w by unfold cut;omega]
  omega

theorem replicate {f : Int → Int} {s a : Int} (m : HasMass f s a) (w : Nat) :
    HasMass (smooth w f) (s+w) (w*a) := by
  intro n t h g
  induction w with
  | zero =>
    simp only [smooth,amount,spread,Int.mul_zero,Int.natCast_zero,Int.zero_mul]
    clear g
    induction n with
    | zero => rfl
    | succ n ih => rw [total,ih];rfl
  | succ w ih =>
    have r : amount (smooth (w+1) f) n t =
        amount (smooth w f) n t + amount f n (t+w) := by
      unfold amount smooth
      rw [← total_add]
      congr 1
      funext k
      rw [spread,Int.mul_add,show k-t-w=k-(t+w) by omega]
    rw [r,ih (by omega),m n _ (by omega) (by omega),Int.natCast_succ,
        Int.add_mul,Int.one_mul]


def normSq (w : Nat) := total (fun k => Seed.sq (mask k * shape w k)) (4*w)

theorem mass (w : Nat) (e : (w:Int)%2=0) :
    total (fun k => mask k * shape w k) (4*w) = (w:Int)*(w*(w*w)) := by
  simpa [amount,shape] using
    (replicate (replicate (replicate (start w e) w) w) w (4*w) 0 (by decide) (by omega))

theorem last (xs : List Int) (z : Int) : (xs ++ [z]).sum = xs.sum + z := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih];omega

theorem total_sum (f : Int → Int) (n : Nat) :
    total f n = Seed.S (List.range n) (fun i => f i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih];simp [Seed.S,List.range_succ,last]

def evenSite (k : Int) : Int := if k%2=0 then 1 else 0
theorem count (w : Nat) : total evenSite (4*w) = 2*w := by
  have t (n : Nat) : total evenSite n = ((n:Int)+1)/2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total,ih,Int.natCast_succ];unfold evenSite;split <;> omega
  rw [t];omega

theorem lower (w : Nat) (e : (w:Int)%2=0) :
    Seed.sq ((w:Int)*(w*(w*w))) ≤ (2*w)*normSq w := by
  let f := fun k => mask k * shape w k
  have eq (k : Int) : evenSite k * f k = f k := by
    unfold f evenSite mask;split <;> simp
  have idemp (k : Int) : Seed.sq (evenSite k)=evenSite k := by
    unfold Seed.sq evenSite;split <;> rfl
  have t := Seed.cs (List.range (4*w)) (fun i => evenSite i) (fun i => f i)
  simp only [Seed.pair,Seed.Q,idemp,eq] at t
  rw [← mass w e,← count w,normSq,total_sum,total_sum,total_sum]
  exact t
end Packet
