module

public import ArrowSector

@[expose] public section

/-!
# A positive form on every finite wave in every tree sector

The two-step flux is a boundary correction for the local energy
identity. It vanishes in the sum for any wave supported below N.
-/
namespace ArrowSector
open Seed

set_option maxHeartbeats 1000000

def square (N : Nat) (b : Int) (l : Nat) (x : Wave) (j : Nat) :=
  mass b l j * degree b l j * delta N j * sq (2*x j-b*x (j+2))

def flux (N : Nat) (b : Int) (l : Nat) (x : Wave) (j : Nat) :=
  mass b l j * degree b l j * delta N j *
    (b*b*sq (x (j+2))-2*b*x j*x (j+2))

def lag (f : Wave) : Wave
  | 0 => 0
  | 1 => 0
  | j+2 => f j

def density (N : Nat) (b : Int) (l : Nat) (x : Wave) (j : Nat) :=
  2*mass b l j*x j*K N b l x j

theorem degree_pos {b : Int} (hb : 2 ≤ b) (l j : Nat) : 0 < degree b l j := by
  cases j with
  | zero => rw [degree]; split <;> omega
  | succ j => rw [degree]; omega

theorem mass_pos {b : Int} (hb : 2 ≤ b) (l j : Nat) : 0 < mass b l j := by
  induction j with
  | zero => rw [mass]; decide
  | succ j ih => rw [mass]; exact Int.mul_pos ih (degree_pos hb l j)

theorem initial_slope (N l : Nat) : delta N 0 ≤ slope N l 0 := by
  unfold slope delta
  have a : (1 : Int) ≤ 2^l := Int.pow_pos (by decide)
  have h := Int.mul_le_mul_of_nonneg_left a (show 0 ≤ (2:Int)^N from
    Int.le_of_lt (Int.pow_pos (by decide)))
  have e : (2:Int)^(N+l) = 2^N*2^l := by
    clear h a
    induction l with
    | zero => simp
    | succ l ih => rw [← Nat.add_assoc, Int.pow_succ, ih,Int.pow_succ 2 l,Int.mul_assoc]
  rw [e,Nat.sub_zero]
  rw [Int.mul_one] at h
  omega

theorem second_slope (N : Nat) {b : Int} (hb : 2 ≤ b) (l : Nat) (h : 0 < N) :
    0 ≤ b*slope N l 1-degree b l 0*slope N l 0-b*delta N 1 := by
  have a : 0 < delta N 1 := Int.pow_pos (by decide)
  rw [step N l 0 h, doubles N 0 h,degree]
  split
  · subst l
    have t : slope N 0 0 = 2*delta N 1 := by
      rw [← doubles N 0 h,slope,delta,Nat.add_zero,Nat.sub_zero]
      omega
    rw [t]
    have m := Int.mul_le_mul_of_nonneg_right hb (Int.le_of_lt a)
    simp only [Int.add_mul,Int.mul_add,Int.one_mul,twice,Nat.reduceAdd]
    omega
  · have m := Int.mul_nonneg (show 0 ≤ b by omega) (Int.le_of_lt a)
    simp only [Int.mul_add,twice,Nat.reduceAdd]
    omega

macro "energy_poly" : tactic => `(tactic| (
  simp only [sq,Nat.add_assoc,Nat.reduceAdd,
    show (4:Int)=1+(1+(1+1)) by rfl,show (2:Int)=1+1 by rfl] <;> renewal_poly))

theorem start_energy (N : Nat) {b : Int} (hb : 2 ≤ b) (l : Nat) (x : Wave) (a : 0 < N) :
    square N b l x 0 ≤ density N b l x 0 + flux N b l x 0 := by
  have e : density N b l x 0 + flux N b l x 0 =
      square N b l x 0 + 4*degree b l 0*(slope N l 0-delta N 0)*sq (x 0) := by
    unfold density flux square
    rw [k_first N b l x a,mass]
    energy_poly
  have d : 0 ≤ slope N l 0-delta N 0 := by have := initial_slope N l; omega
  have m := Int.mul_nonneg (Int.mul_nonneg
    (Int.mul_nonneg (by decide : (0:Int) ≤ 4) (Int.le_of_lt (degree_pos hb l 0))) d)
    (sq_nn (x 0))
  omega

theorem next_energy (N : Nat) {b : Int} (hb : 2 ≤ b) (l : Nat) (x : Wave) (a : 1 < N) :
    square N b l x 1 ≤ density N b l x 1 + flux N b l x 1 := by
  have e : density N b l x 1 + flux N b l x 1 =
      square N b l x 1 +
      4*mass b l 1*(b*slope N l 1-degree b l 0*slope N l 0-b*delta N 1)*sq (x 1) := by
    unfold density flux square
    rw [k_second N b l x a,show degree b l 1=b by rfl]
    energy_poly
  have m := Int.mul_nonneg (Int.mul_nonneg
    (Int.mul_nonneg (by decide : (0:Int) ≤ 4) (Int.le_of_lt (mass_pos hb l 1)))
    (second_slope N hb l (by omega))) (sq_nn (x 1))
  omega

theorem interior_energy (N : Nat) (b : Int) (l : Nat) (x : Wave)
    (j : Nat) (a : j+2 < N) :
    square N b l x (j+2) + flux N b l x j =
    density N b l x (j+2) + flux N b l x (j+2) := by
  unfold density flux square
  rw [k_later N b l x j a,mass,mass,
    doubles N j (by omega),doubles N (j+1) (by omega),
    show degree b l (j+1)=b by rfl,show degree b l (j+2)=b by rfl]
  energy_poly

end ArrowSector
