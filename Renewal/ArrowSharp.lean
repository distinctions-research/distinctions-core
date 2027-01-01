module

public import ArrowStrict

@[expose] public section

/-!
# The unique dyadic correction at three letters

Write C for the scale and a for the first slope increment, so
the unscaled slope profile is 1 - (2a/C) 2^(-n). Separate even
and odd coordinates after the diagonal rescaling of the quadratic
form. Any negative endpoint term can be detected by a finite taper.
-/
namespace ArrowSharp
open RecordArrow

def taper : Nat → List Int
  | 0 => []
  | n+1 => (n:Int)::taper n

theorem taper_shape (n : Nat) : gaps n (taper n) = 2*(n:Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [taper,gaps,ih,Int.natCast_succ]
    rw [show (n:Int)+1-n=1 by omega,Int.one_mul]
    omega

def row (weight boundary p : Int) (xs : List Int) :=
  weight * gaps p xs + 2*boundary*(p*p)

theorem witness (w e : Int) (live : 0 < w) (bad : e < 0) :
    row w e (w+1) (taper (w+1).toNat) < 0 := by
  have g := taper_shape (w+1).toNat
  rw [show (((w+1).toNat):Int)=w+1 by omega] at g
  have t : e*(w+1) ≤ -(w+1) := by
    have q := Int.mul_le_mul_of_nonneg_right
      (show e ≤ -1 by omega) (show 0 ≤ w+1 by omega)
    simp only [Int.neg_mul,Int.one_mul] at q
    exact q
  have x := Int.mul_neg_of_neg_of_pos
    (show w+e*(w+1) < 0 by omega) (show 0 < w+1 by omega)
  have id : row w e (w+1) (taper (w+1).toNat) = 2*((w+e*(w+1))*(w+1)) := by
    rw [row,g]
    renewal_poly
  omega

theorem row_test (w e : Int) (live : 0 < w) :
    (∀ p xs, 0 ≤ row w e p xs) ↔ 0 ≤ e := by
  constructor
  · intro h
    by_cases k : e<0
    · have u := witness w e live k
      have a := h (w+1) (taper (w+1).toNat)
      omega
    · omega
  · intro h p xs
    exact Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt live) (vanishing p xs).1)
      (Int.mul_nonneg (by omega) (sq_nonneg p))

theorem strict_row (w e p : Int) (xs : List Int) (live : 0 < w)
    (ok : 0 ≤ e) (nz : p ≠ 0 ∨ ∃ q ∈ xs, q ≠ 0) : 0 < row w e p xs := by
  have a := positive_current p xs nz
  rw [identity] at a
  exact Int.add_pos_of_pos_of_nonneg (Int.mul_pos live a)
    (Int.mul_nonneg (by omega) (sq_nonneg p))

def evenCharge (c a : Int) := (c-2*a)-a
def oddCharge (b c a : Int) := 2*(b*(c-a)-(b+1)*(c-2*a))-b*a

theorem charges (b c a : Int) :
    evenCharge c a = c-3*a ∧ oddCharge b c a = (b+4)*a-2*c := by
  unfold evenCharge oddCharge
  constructor <;> renewal_poly

def works (b c a : Int) :=
  (∀ p xs, 0 ≤ row a (evenCharge c a) p xs) ∧
  (∀ p xs, 0 ≤ row (b*a) (oddCharge b c a) p xs)

theorem interval (b c a : Int) (hb : 0 < b) (ha : 0 < a) :
    works b c a ↔ 2*c ≤ (b+4)*a ∧ 3*a ≤ c := by
  rw [works,row_test _ _ ha,row_test _ _ (Int.mul_pos hb ha),
    (charges b c a).1,(charges b c a).2]
  omega

theorem three_letters (c a : Int) (ha : 0 < a) : works 2 c a ↔ c = 3*a := by
  rw [interval _ _ _ (by decide) ha]
  omega

theorem two_letters (c a : Int) (ha : 0 < a) : ¬ works 1 c a := by
  rw [interval _ _ _ (by decide) ha]
  omega

/-! A general geometric profile has slope 1-(x/c)(u/v)^n,
with positive c, x and 0 < u < v. The endpoint tests below
clear their common positive denominators. -/

def generalEven (c x u v : Int) := 2*u*(c-x)-x*(v-u)
def generalOdd (b c x u v : Int) := b*x*(v-u)-2*v*(c-x)

theorem geometric_charges (b c x u v : Int) :
    generalEven c x u v = 2*u*c-x*(v+u) ∧
    generalOdd b c x u v = x*(2*v+b*(v-u))-2*v*c := by
  unfold generalEven generalOdd
  constructor <;> renewal_poly

theorem min_ratio (b c x u v : Int) (hx : 0 < x) (hu : 0 < u) (hv : u < v)
    (a : 0 ≤ generalEven c x u v) (d : 0 ≤ generalOdd b c x u v) :
    v ≤ b*u := by
  have e : v*generalEven c x u v + u*generalOdd b c x u v =
      (x*(v-u))*(b*u-v) := by
    unfold generalEven generalOdd
    renewal_poly
  have p := Int.add_nonneg (Int.mul_nonneg (show 0 ≤ v by omega) a)
    (Int.mul_nonneg (show 0 ≤ u by omega) d)
  rw [e] at p
  have z := Int.mul_pos hx (show 0 < v-u by omega)
  by_cases q : b*u < v
  · have w := Int.mul_neg_of_pos_of_neg z (show b*u-v<0 by omega)
    omega
  · omega

theorem feasible_ratio (b u v : Int) (hu : 0 < u) (hv : u < v)
    (h : v ≤ b*u) :
    0 < v+u ∧ generalEven (v+u) (2*u) u v = 0 ∧
    0 ≤ generalOdd b (v+u) (2*u) u v := by
  have e : generalOdd b (v+u) (2*u) u v = (2*(v-u))*(b*u-v) := by
    unfold generalOdd
    renewal_poly
  rw [e]
  refine ⟨by omega, ?_, Int.mul_nonneg (by omega) (by omega)⟩
  unfold generalEven
  renewal_poly

theorem smallest_three (c x u v : Int) (hx : 0 < x) (hu : 0 < u) (hv : u < v)
    (a : 0 ≤ generalEven c x u v) (d : 0 ≤ generalOdd 2 c x u v) :
    v ≤ 2*u := by
  have := min_ratio 2 c x u v hx hu hv a d
  omega

/-- Existence of a rational geometric correction satisfying the two
root endpoint conditions, including an explicit extremal choice. -/
theorem geometric_iff (b u v : Int) (hu : 0 < u) (hv : u < v) :
    (∃ c x : Int, 0 < c ∧ 0 < x ∧ 0 ≤ generalEven c x u v ∧
      0 ≤ generalOdd b c x u v) ↔ v ≤ b*u := by
  constructor
  · rintro ⟨c,x,_,hx,a,d⟩
    exact min_ratio b c x u v hx hu hv a d
  · intro h
    obtain ⟨hc,a,d⟩ := feasible_ratio b u v hu hv h
    exact ⟨v+u,2*u,hc,by omega,by omega,d⟩

end ArrowSharp
