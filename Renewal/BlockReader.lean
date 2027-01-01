module

public import RenewalLaw

@[expose] public section

/-!
# A biased reader on two consecutive blocks

The m positive sites precede k negative sites in clockwise order.
Independent inputs have integer weights p for plus and q for minus.
A match moves the reader clockwise. Every other input sends it back.
For p > q > 0 and m > k > 0 the weights below are strictly positive.
Divide by Z to normalize. Divide the edge current by (p+q) Z to get
its probability per tick. No mixing or observation claim is used.

The common integer scale is D = p^m q^k - q^m p^k. In units of D
the final positive site has weight 1+x, with
x = (p+q) (p^k - q^k) p^(m-1) / D.
-/
namespace BlockReader
open Collision Seed

def gap (p q : Int) (n : Nat) := p^n - q^n
def D (p q : Int) (m k : Nat) := p^m*q^k - q^m*p^k
def term (p q : Int) (n i : Nat) := p^i * q^(n-1-i)
def plus (p q : Int) (m k i : Nat) :=
  D p q m k + (p+q)*gap p q k*term p q m i
def minus (p q : Int) (m k t : Nat) :=
  -D p q m k + (p+q)*gap p q m*term q p k t

theorem term_link (p q : Int) (n i : Nat) (inside : i+1 < n) :
    p*term p q n i = q*term p q n (i+1) := by
  unfold term
  rw [show n-1-i = n-1-(i+1)+1 by omega,Int.pow_succ,Int.pow_succ p i]
  ac_rfl

theorem plus_edge (p q : Int) (m k i : Nat) (inside : i+1 < m) :
    p*plus p q m k i - q*plus p q m k (i+1) = (p-q)*D p q m k := by
  unfold plus
  rw [Int.mul_add, Int.mul_add, Int.mul_left_comm p ((p+q)*_),
    Int.mul_left_comm q ((p+q)*_),term_link p q m i inside,Int.sub_mul]
  omega

theorem minus_edge (p q : Int) (m k t : Nat) (inside : t+1 < k) :
    q*minus p q m k t - p*minus p q m k (t+1) = (p-q)*D p q m k := by
  unfold minus
  rw [Int.mul_add,Int.mul_add,Int.mul_left_comm p ((p+q)*_),
    Int.mul_left_comm q ((p+q)*_),term_link q p k t inside,Int.sub_mul,Int.mul_neg,Int.mul_neg]
  omega

theorem last_term (p q : Int) (n : Nat) (pos : 0 < n) :
    p*term p q n (n-1) = p^n := by
  rw [term,Nat.sub_self,Int.pow_zero,Int.mul_one,← Int.pow_succ',Nat.sub_add_cancel pos]

theorem first_term (p q : Int) (n : Nat) (pos : 0 < n) :
    q*term p q n 0 = q^n := by
  rw [term,Int.pow_zero,Int.one_mul,Nat.sub_zero,← Int.pow_succ',Nat.sub_add_cancel pos]

theorem plus_seam (p q : Int) (m k : Nat) (hm : 0 < m) (hk : 0 < k) :
    p*plus p q m k (m-1) - p*minus p q m k 0 = (p-q)*D p q m k := by
  unfold plus minus
  rw [Int.mul_add,Int.mul_add,Int.mul_left_comm p ((p+q)*_),last_term _ _ _ hm,
    Int.mul_left_comm p ((p+q)*_),first_term _ _ _ hk]
  unfold D gap
  renewal_poly

theorem minus_seam (p q : Int) (m k : Nat) (hm : 0 < m) (hk : 0 < k) :
    q*minus p q m k (k-1) - q*plus p q m k 0 = (p-q)*D p q m k := by
  unfold plus minus
  rw [Int.mul_add,Int.mul_add,Int.mul_left_comm q ((p+q)*_),last_term _ _ _ hk,
    Int.mul_left_comm q ((p+q)*_),first_term _ _ _ hm]
  unfold D gap
  renewal_poly

def site (p q : Int) (m k i : Nat) :=
  if i < m then plus p q m k i else minus p q m k (i-m)
def cw (p q : Int) (m k i : Nat) := (if i < m then p else q)*site p q m k i
def ccw (p q : Int) (m k i : Nat) := (if i < m then q else p)*site p q m k i
def next (n i : Nat) := if i+1 < n then i+1 else 0
def prev (n i : Nat) := if i = 0 then n-1 else i-1

theorem edge_current (p q : Int) (m k i : Nat) (hm : 0 < m) (hk : 0 < k)
    (hi : i < m+k) :
    cw p q m k i - ccw p q m k (next (m+k) i) = (p-q)*D p q m k := by
  unfold cw ccw site next
  by_cases a : i < m
  · rw [ite_eq_left a,ite_eq_left a,ite_eq_left (show i+1 < m+k by omega)]
    by_cases b : i+1 < m
    · rw [ite_eq_left b,ite_eq_left b]; exact plus_edge _ _ _ _ _ b
    · rw [ite_eq_right b,ite_eq_right b,show i+1-m=0 by omega,show i=m-1 by omega]
      exact plus_seam _ _ _ _ hm hk
  · rw [ite_eq_right a,ite_eq_right a]
    by_cases b : i+1 < m+k
    · have c : ¬i+1 < m := by omega
      rw [ite_eq_left b,ite_eq_right c,ite_eq_right c,show i+1-m=i-m+1 by omega]
      exact minus_edge _ _ _ _ _ (by omega)
    · rw [ite_eq_right b,ite_eq_left hm,ite_eq_left hm,show i-m=k-1 by omega]
      exact minus_seam _ _ _ _ hm hk

theorem stationary (p q : Int) (m k i : Nat) (hm : 0 < m) (hk : 0 < k)
    (hi : i < m+k) :
    cw p q m k (prev (m+k) i) + ccw p q m k (next (m+k) i) = (p+q)*site p q m k i := by
  have within : prev (m+k) i < m+k := by unfold prev; split <;> omega
  have e : next (m+k) (prev (m+k) i) = i := by
    unfold next prev
    split <;> split <;> omega
  have b := edge_current p q m k _ hm hk within
  rw [e] at b
  have a := edge_current p q m k i hm hk hi
  have s : cw p q m k i + ccw p q m k i = (p+q)*site p q m k i := by
    unfold cw ccw
    split <;> rw [Int.add_mul] <;> omega
  omega

/-! ## Block masses and signed weight -/

theorem partial_series (p q : Int) (n j : Nat) (limit : j ≤ n) :
    (p-q)*total (term p q n) j = p^j*q^(n-j) - q^n := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    rw [total,Int.mul_add,ih (by omega),term,Int.pow_succ p j,
      show n-1-j = n-(j+1) by omega,show n-j = n-(j+1)+1 by omega,
      Int.pow_succ q (n-(j+1))]
    renewal_poly

theorem geometric (p q : Int) (n : Nat) :
    (p-q)*total (term p q n) n = gap p q n := by
  simpa [gap] using partial_series p q n n (Nat.le_refl n)

theorem affine (n : Nat) (a b : Int) (f : Nat → Int) :
    total (fun i => a+b*f i) n = n*a + b*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,total,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.mul_add]
    omega

def correction (p q : Int) (m k : Nat) := (p+q)*gap p q m*gap p q k

theorem positive_mass (p q : Int) (m k : Nat) :
    (p-q)*total (plus p q m k) m = (p-q)*(m*D p q m k) + correction p q m k := by
  change (p-q)*total (fun i => D p q m k + (p+q)*gap p q k*term p q m i) m = _
  rw [affine,Int.mul_add,Int.mul_left_comm (p-q) ((p+q)*_),geometric]
  unfold correction
  ac_rfl

theorem negative_mass (p q : Int) (m k : Nat) :
    (p-q)*total (minus p q m k) k = correction p q m k - (p-q)*(k*D p q m k) := by
  change (p-q)*total (fun t => -D p q m k + (p+q)*gap p q m*term q p k t) k = _
  have e : (p-q)*total (term q p k) k = gap p q k := by
    rw [show p-q = -(q-p) by omega,Int.neg_mul,geometric]
    unfold gap
    omega
  rw [affine,Int.mul_add,Int.mul_left_comm (p-q) ((p+q)*_),e,Int.mul_neg,Int.mul_neg]
  unfold correction
  omega

def Z (p q : Int) (m k : Nat) := total (site p q m k) (m+k)

theorem split_sum (p q : Int) (m k : Nat) :
    Z p q m k = total (plus p q m k) m + total (minus p q m k) k := by
  have first (j : Nat) (h : j ≤ m) :
      total (site p q m k) j = total (plus p q m k) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [total,total,ih (by omega),site,ite_eq_left (show j<m by omega)]
  have both (t : Nat) :
      total (site p q m k) (m+t) = total (plus p q m k) m + total (minus p q m k) t := by
    induction t with
    | zero => rw [Nat.add_zero,first _ (Nat.le_refl m),total,Int.add_zero]
    | succ t ih =>
      rw [Nat.add_succ,total,ih,site,ite_eq_right (show ¬m+t<m by omega),
        Nat.add_sub_cancel_left,total,Int.add_assoc]
  exact both k

theorem normalize (p q : Int) (m k : Nat) :
    (p-q)*Z p q m k =
    (p-q)*((m : Int)-k)*D p q m k + 2*correction p q m k := by
  rw [split_sum,Int.mul_add,positive_mass,negative_mass,Int.mul_assoc (p-q),
      Int.sub_mul (m : Int) k,Int.mul_sub (p-q)]
  omega

/-- The two geometric corrections cancel in the signed numerator.
Divide by Z to obtain the mean sign seen at the reader's position. -/
theorem mean_sign (p q : Int) (m k : Nat) (bias : q < p) :
    total (plus p q m k) m - total (minus p q m k) k = ((m : Int)+k)*D p q m k := by
  have e : (p-q)*(total (plus p q m k) m - total (minus p q m k) k) =
      (p-q)*(((m : Int)+k)*D p q m k) := by
    rw [Int.mul_sub,positive_mass,negative_mass,Int.add_mul,Int.mul_add]
    omega
  exact Int.eq_of_mul_eq_mul_left (by omega) e

theorem two_to_one (m k : Nat) :
    Z 2 1 m k = ((m : Int)-k)*(2^m-2^k) + 6*((2^m-1)*(2^k-1)) := by
  have e := normalize 2 1 m k
  have ones (n : Nat) : (1 : Int)^n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Int.pow_succ,ih,Int.mul_one]
  simp only [D,correction,gap,ones,Int.one_mul,Int.mul_one,show (2:Int)-1 = 1 by decide] at e
  rw [e]
  congr 1
  change _ = ((2:Int)*(2+1))*((2^m-1)*(2^k-1))
  ac_rfl

/-! ## Positivity on the stated domain -/

variable {p q : Int} {m k : Nat}

theorem gap_pos (bias : q < p) (live : 0 < q) (n : Nat) (hn : 0 < n) :
    0 < gap p q n := by
  have pow (i : Nat) : q^(i+1) < p^(i+1) := by
    induction i with
    | zero =>
      change q^1 < p^1
      rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.pow_zero,Int.one_mul,Int.one_mul]
      exact bias
    | succ i ih =>
      rw [Int.pow_succ q (i+1),Int.pow_succ p (i+1)]
      exact Int.lt_trans (Int.mul_lt_mul_of_pos_right ih live)
        (Int.mul_lt_mul_of_pos_left bias (Int.pow_pos (by omega)))
  have t := pow (n-1)
  rw [Nat.sub_add_cancel hn] at t
  unfold gap
  omega

theorem scale_pos (bias : q < p) (live : 0 < q) (longer : k < m) : 0 < D p q m k := by
  induction k generalizing m with
  | zero =>
    simpa only [D,gap,Int.pow_zero,Int.mul_one] using gap_pos bias live m longer
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      have e : D p q (m+1) (k+1) = p*q*D p q m k := by
        unfold D
        rw [Int.pow_succ p m,Int.pow_succ q k,Int.pow_succ q m,Int.pow_succ p k]
        renewal_poly
      rw [e]
      exact Int.mul_pos (Int.mul_pos (by omega) live) (ih (by omega))

theorem minus_last_pos (bias : q < p) (live : 0 < q) (hk : 0 < k) (hm : 0 < m) :
    0 < minus p q m k (k-1) := by
  have a := gap_pos bias live k hk
  have b := gap_pos bias live m hm
  have eq : minus p q m k (k-1) =
      p*gap p q m*term q p k (k-1) + q^m*gap p q k := by
    unfold minus
    rw [Int.add_mul,Int.add_mul,Int.mul_right_comm q, last_term _ _ _ hk]
    unfold gap D
    renewal_poly
  rw [eq]
  have t : 0 < term q p k (k-1) := Int.mul_pos (Int.pow_pos live) (Int.pow_pos (by omega))
  exact Int.add_pos (Int.mul_pos (Int.mul_pos (by omega) b) t)
    (Int.mul_pos (Int.pow_pos live) a)

theorem site_pos (bias : q < p) (live : 0 < q) (longer : k < m) (hk : 0 < k)
    (i : Nat) (hi : i < m+k) : 0 < site p q m k i := by
  have d := scale_pos bias live longer
  have hp : 0 < p := by omega
  unfold site
  split
  · exact Int.add_pos d (Int.mul_pos (Int.mul_pos (by omega) (gap_pos bias live k hk))
      (Int.mul_pos (Int.pow_pos hp) (Int.pow_pos live)))
  · let rec good (t : Nat) (ht : t < k) : 0 < minus p q m k t := by
      by_cases e : t = k-1
      · rw [e]; exact minus_last_pos bias live hk (by omega)
      · have a := good (t+1) (by omega)
        have b := minus_edge p q m k t (by omega)
        have c := Int.mul_pos (show 0 < p-q by omega) d
        have z := Int.mul_pos hp a
        apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt live)
        rw [Int.mul_zero]
        omega
    termination_by k - t
    exact good (i-m) (by omega)

theorem normalizer_pos (bias : q < p) (live : 0 < q) (longer : k < m) (hk : 0 < k) :
    0 < Z p q m k := by
  have all : total (fun _ => 1) (m+k) ≤ Z p q m k := by
    apply total_le
    intro i hi
    have z := site_pos bias live longer hk i hi
    omega
  rw [total_const,Int.mul_one] at all
  omega

/-- The mean sign times the input bias equals the expected clockwise
displacement per tick. A full lap counts m+k edge crossings. -/
theorem displacement (p q : Int) (m k : Nat) (bias : q < p) :
    (p-q)*(total (plus p q m k) m - total (minus p q m k) k) =
      ((m : Int)+k)*((p-q)*D p q m k) := by
  rw [mean_sign p q m k bias,Int.mul_left_comm]

end BlockReader
