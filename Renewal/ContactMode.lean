module

public import RenewalLaw

@[expose] public section

/-!
# Persistence of a spontaneous polarity in the direct contact rule

There are 10,000 reports and one independent fresh input per call
with probability 9/10. Counts include all nonflips. X counts positives,
Y counts negatives. In the reflected branch X counts negatives instead.
A directional repair is the signed work K = heading(left) * J.
Its accumulated sign, unlike X itself, is odd under reversal of the
labeled contacts. This calculation certifies the finite coefficients
used by the stopping-time and concentration proof in the note.
-/
namespace ContactMode
open Collision

def A : Int := pairs 10000
def Z : Int := trials 9 1 10000

theorem dimensions : A = 99970002 ∧ Z = 9997000200000 := by decide

theorem compensate (x y : Int) :
    4*count 9 1 x y directed - 5*drift 9 1 x y = (x-y)*pairs (x+y) := by
  have h := renewal_identity 9 1 x y
  rw [show (9:Int)-1 = 8 by decide,show (9:Int)+1 = 10 by decide,
    show (2:Int)*1*1 = 2 by decide,Int.mul_assoc 2] at h
  omega

def correction (l r t u : Bool) :=
  4*directed l r t u - 5*(posStep l r t u - negStep l r t u)

theorem bounded (l r t u : Bool) :
    -5 ≤ correction l r t u ∧ correction l r t u ≤ 5 := by decide +revert

theorem on_change (l r t u : Bool) :
    directed l r t u ≠ 0 → directed l r t u = posStep l r t u - negStep l r t u := by
  decide +revert

theorem aligned {x y : Int} (n : x+y = 10000) (hx : 7000 ≤ x) :
    Z ≤ 25*(4*count 9 1 x y directed - 5*drift 9 1 x y) := by
  rw [compensate,n,show pairs 10000 = 99970002 by decide, dimensions.2]
  omega

theorem product_lower {x y : Int} (n : x+y = 10000)
    (hx : 2000 ≤ x) (hy : 2000 ≤ y) : 16000000 ≤ x*y := by
  have h := Int.mul_nonneg (show 0 ≤ x-2000 by omega) (show 0 ≤ y-2000 by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at h
  omega

theorem product_upper {x y : Int} (n : x+y = 10000) (hx : 9000 ≤ x) :
    x*y ≤ 9000000 := by
  have h := Int.mul_nonneg (show 0 ≤ x-9000 by omega) (show 0 ≤ 1000-y by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at h
  omega

theorem drift_eq {x y : Int} (n : x+y = 10000) :
    drift 9 1 x y = (x-y)*(8*(x*y)-99970002) := by
  rw [feedback,n,show pairs 10000 = 99970002 by decide]
  renewal_poly

theorem nonnegative_product (x : Int) : 0 ≤ x*(x-1) := by
  by_cases p : 1 ≤ x
  · exact Int.mul_nonneg (by omega) (by omega)
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem rise_expansion {x y : Int} (n : x+y = 10000) :
    rise 9 1 x y = y*(99970002 + 8*(x*(x-1))) := by
  unfold rise
  rw [n,show pairs 10000 = 99970002 by decide]
  renewal_poly

theorem creation {x y : Int} (n : x+y = 10000) (hx : 2000 ≤ x) (hy : 2000 ≤ y) :
    Z ≤ 10*((x-y)*drift 9 1 x y + flips 9 1 x y) := by
  have t := product_lower n hx hy
  have h := Int.mul_nonneg (Seed.sq_nn (x-y))
    (show 0 ≤ 8*(x*y)-99970002 by omega)
  unfold Seed.sq at h
  rw [Int.mul_assoc,← drift_eq n] at h
  have a := Int.mul_nonneg (show 0 ≤ y by omega) (nonnegative_product x)
  have b := Int.mul_nonneg (show 0 ≤ x by omega) (nonnegative_product y)
  rw [dimensions.2,flips,rise_expansion n,rise_expansion (by omega : y+x = 10000),
    Int.mul_add y,Int.mul_add x,Int.mul_left_comm y 8,Int.mul_left_comm x 8]
  omega

theorem rise_cap {x y t u : Int} (n : x+y = 10000)
    (hx : 1 ≤ x) (hy : 0 ≤ y) (small : x ≤ t) (small' : y ≤ u) :
    rise 9 1 x y ≤ u*(99970002 + 8*(t*t)) := by
  have sq : x*(x-1) ≤ t*t :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  rw [rise_expansion n]
  have a := nonnegative_product x
  exact Int.mul_le_mul small' (by omega) (by omega) (by omega)

theorem inner_barrier {x y : Int} (n : x+y = 10000)
    (low : 7000 ≤ x) (high : x ≤ 8000) :
    21*rise 9 1 y x ≤ 20*rise 9 1 x y := by
  have a := product_lower n (by omega) (by omega)
  have b := Int.mul_le_mul (show 4000 ≤ x-y by omega)
    (show 28000000 ≤ 8*(x*y)-99970002 by omega) (by omega) (by omega)
  rw [← drift_eq n] at b
  unfold drift at b
  have c := rise_cap (by omega : y+x = 10000) (by omega) (by omega)
    (by omega : y ≤ 3000) (by omega : x ≤ 10000)
  omega

theorem outer_barrier {x y : Int} (n : x+y = 10000)
    (low : 9000 ≤ x) (high : x ≤ 9500) :
    11*rise 9 1 x y ≤ 10*rise 9 1 y x := by
  have a := product_upper n low
  have b := Int.mul_le_mul (show 8000 ≤ x-y by omega)
    (show 27000000 ≤ 99970002-8*(x*y) by omega) (by omega) (by omega)
  rw [← Int.neg_sub (8*(x*y)) 99970002,Int.mul_neg,← drift_eq n] at b
  unfold drift at b
  have c := rise_cap n (by omega) (by omega)
    (by omega : x ≤ 10000) (by omega : y ≤ 1000)
  omega


/-- The distance i counts steps away from the bad boundary.
The walk stops at 0 (failure) or m (return to safety). -/
def scale (a b : Int) (m i : Nat) := a^i*b^(m-i)

theorem step {a b : Int} {m i : Nat} (h : i < m) :
    b*scale a b m (i+1) = a*scale a b m i := by
  unfold scale
  rw [show m-i = m-(i+1)+1 by omega,Int.pow_succ,Int.pow_succ]
  ac_rfl

theorem barrier {a b U D H z : Int} {m i : Nat}
    (pa : 0 < a) (order : a ≤ b) (hi : 0 < i) (small : i < m)
    (sum : D+U+H = z) (bias : b*D ≤ a*U) :
    D*scale a b m (i-1) + U*scale a b m (i+1) + H*scale a b m i ≤ z*scale a b m i := by
  have left : a*scale a b m (i-1) = b*scale a b m i := by
    rw [← step (by omega : i-1 < m),Nat.sub_add_cancel hi]
  have r := step (a := a) (b := b) small
  let V := scale a b m i
  have live : 0 ≤ V := Int.le_of_lt (Int.mul_pos (Int.pow_pos pa) (Int.pow_pos (by omega)))
  have ok := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ b-a by omega)
    (show 0 ≤ a*U-b*D by omega)) live
  have e : (a*b)*(z*V) - (a*b)*(D*scale a b m (i-1) +
      U*scale a b m (i+1) + H*V) = (b-a)*(a*U-b*D)*V := by
    rw [Int.mul_add,Int.mul_add,show a*b*(D*scale a b m (i-1)) =
      b*D*(a*scale a b m (i-1)) by ac_rfl, left,
      show a*b*(U*scale a b m (i+1)) = a*U*(b*scale a b m (i+1)) by ac_rfl, r, ← sum]
    unfold V
    renewal_poly
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos pa (by omega : 0 < b))
  unfold V at e ok
  omega

def exits (m : Nat) (z : Int) (D U H : Nat → Int) : Nat → Nat → Int
  | 0, i => if i = 0 then 1 else 0
  | t+1, i =>
    if i = 0 then z^(t+1)
    else if i < m then
      D i * exits m z D U H t (i-1) + U i * exits m z D U H t (i+1) +
        H i * exits m z D U H t i
    else 0

/-- Multiply by the number b^i of denominator units to obtain the
geometric upper bound. No assumption that the walk leaves in time. -/
theorem finite_exit {a b z : Int} {m : Nat} {D U H : Nat → Int}
    (pa : 0 < a) (order : a ≤ b) (pz : 0 < z)
    (rates : ∀ i, 0 < i → i < m →
      0 ≤ D i ∧ 0 ≤ U i ∧ 0 ≤ H i ∧ D i+U i+H i = z ∧ b*D i ≤ a*U i)
    (t i : Nat) :
    b^m * exits m z D U H t i ≤ z^t * scale a b m i := by
  have pb : 0 < b := by omega
  have live (j : Nat) : 0 < scale a b m j :=
    Int.mul_pos (Int.pow_pos pa) (Int.pow_pos pb)
  induction t generalizing i with
  | zero =>
    by_cases u : i=0
    · subst i; simp [exits,scale]
    · simpa [exits,u] using (Int.le_of_lt (live i))
  | succ t ih =>
    by_cases u : i=0
    · subst i; simp [exits,scale,Int.mul_comm]
    by_cases k : i < m
    · obtain ⟨posD,posU,posH,tally,bias⟩ := rates i (by omega) k
      have bound := barrier (a := a) (b := b) pa order (by omega : 0 < i) k tally bias
      have a1 := Int.mul_le_mul_of_nonneg_left (ih (i-1)) posD
      have a2 := Int.mul_le_mul_of_nonneg_left (ih (i+1)) posU
      have a3 := Int.mul_le_mul_of_nonneg_left (ih i) posH
      have a4 := Int.mul_le_mul_of_nonneg_left bound (show 0 ≤ z^t from Int.le_of_lt (Int.pow_pos pz))
      rw [exits,ite_eq_right u,ite_eq_left k,Int.mul_add,Int.mul_add,
        Int.mul_left_comm (b^m) (D i),Int.mul_left_comm (b^m) (U i),
        Int.mul_left_comm (b^m) (H i), Int.pow_succ,Int.mul_assoc]
      rw [Int.mul_add,Int.mul_add,Int.mul_left_comm (z^t) (D i),
        Int.mul_left_comm (z^t) (U i),Int.mul_left_comm (z^t) (H i)] at a4
      exact Int.le_trans (Int.add_le_add (Int.add_le_add a1 a2) a3) a4
    · have r : 0 < z^(t+1)*scale a b m i := Int.mul_pos (Int.pow_pos pz) (live i)
      simpa [exits,u,k] using Int.le_of_lt r

theorem powers :
    (10:Nat)^22 * 20^999 < 7*21^999 ∧
    (10:Nat)^22 * 10^499 < 23*11^499 := by decide +kernel

theorem margin {K diff cond : Int}
    (bad : K ≤ 0) (movement : -10000 ≤ diff)
    (mean : 400000 ≤ cond) :
    4*K - 5*diff - cond ≤ -350000 := by omega

theorem exponent : 2*350000^2 = (245:Nat)*(10^7*10^2) := by decide


def event (s : Int) (l r t u : Bool) : Int :=
  if directed l r t u = s then 1 else 0

/-- Count two disjoint, opposite outcomes of the next signed contact
before the three roles are selected. Other contributions are nonnegative. -/
theorem positive_count (x y : Int) :
    count 9 1 x y (event 1) = 9*x*(x-1)*y + y*(y-1)*(y-2) := by
  unfold count atCell
  simp [event,directed,signed,flow,contact,heading,burn]
  renewal_poly

theorem negative_count (x y : Int) :
    count 9 1 x y (event (-1)) = 9*y*(y-1)*x + x*(x-1)*(x-2) := by
  unfold count atCell
  simp [event,directed,signed,flow,contact,heading,burn]
  renewal_poly

theorem unknown_role {x y : Int} (low : 7000 ≤ x) (opp : 500 ≤ y) :
    Z < 50*count 9 1 x y (event 1) ∧ Z < 50*count 9 1 x y (event (-1)) := by
  rw [positive_count,negative_count,dimensions.2]
  have sq := Int.mul_le_mul low (show 6999 ≤ x-1 by omega) (by omega) (by omega)
  have a := Int.mul_le_mul sq opp (by omega) (by omega)
  have b := Int.mul_le_mul sq (show 6998 ≤ x-2 by omega) (by omega) (by omega)
  have c := Int.mul_nonneg (nonnegative_product y) (show 0 ≤ y-2 by omega)
  have d := Int.mul_nonneg (nonnegative_product y) (show 0 ≤ x by omega)
  rw [Int.mul_assoc 9 x,Int.mul_assoc 9,Int.mul_assoc 9 y,Int.mul_assoc 9 (y*_) x]
  omega

end ContactMode
