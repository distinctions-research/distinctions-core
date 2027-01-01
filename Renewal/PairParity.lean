module

public import Std

@[expose] public section

/-!
# Two occupied spins record the parity of midpoint faults

Recursion LXI, Pair Parity Addendum. A coefficient pair (r,s) stands
for r + i s / √10. Indices in order are the two contacts, the two
spins, and the component of the pair. The calculation acts on arbitrary
integer arrays, so it includes every computational basis column.

At the specified time, each endpoint half pulse is
(I - i G/√10)/√2. We multiply this matrix by 10√2 to keep every
operation integral. The spin faults are Z X, which differ from Y
only by a global phase per fault. The time-to-pulse formula is an
analytic input. No matrix exponential is approximated here.
-/

namespace PairParity

abbrev Vec := Bool → Bool → Bool → Bool → Bool → Int
abbrev Op := Vec → Vec

def negIf (b : Bool) (x : Int) := if b then -x else x
def scale (n : Int) (v : Vec) : Vec := fun i j s t q => n * v i j s t q
def addV (u v : Vec) : Vec := fun i j s t q => u i j s t q + v i j s t q
def A (v : Vec) : Vec := fun i j s t q =>
  3 * v (!i) j (!s) t q + negIf s (v i (!j) s t q)
def B (v : Vec) : Vec := fun i j s t q =>
  v (!i) j s (!t) q + 3 * negIf t (v i (!j) s t q)
def fault (a b : Bool) (v : Vec) : Vec := fun i j s t q =>
  negIf (a && s) (negIf (b && t) (v i j (s ^^ a) (t ^^ b) q))

theorem square_A (v : Vec) : A (A v) = scale 10 v := by
  funext i j s t q
  cases s <;> simp [A,negIf,scale] <;> omega

theorem square_B (v : Vec) : B (B v) = scale 10 v := by
  funext i j s t q
  cases t <;> simp [B,negIf,scale] <;> omega

theorem endpoint_commute (v : Vec) : A (B v) = B (A v) := by
  funext i j s t q
  cases s <;> cases t <;> simp [A,B,negIf] <;> omega

/-- The two contact transitions have explicit inverses after division by eight. -/
def stepX (v : Vec) : Vec := fun i j s t q =>
  3 * v i j (!s) t q + v i j s (!t) q
def stepZ (v : Vec) : Vec := fun i j s t q =>
  negIf s (v i j s t q) + 3 * negIf t (v i j s t q)
def undoX (v : Vec) : Vec := fun i j s t q =>
  3 * v i j (!s) t q - v i j s (!t) q
def undoZ (v : Vec) : Vec := fun i j s t q =>
  3 * negIf t (v i j s t q) - negIf s (v i j s t q)

theorem channels (v : Vec) (i j s t q : Bool) :
    addV (A v) (B v) i j s t q = stepX v (!i) j s t q + stepZ v i (!j) s t q := by
  dsimp only [A,B,stepX,stepZ,addV]
  omega

theorem no_kernel_X (v : Vec) : undoX (stepX v) = scale 8 v := by
  funext i j s t q
  simp [undoX,stepX,scale]
  omega

theorem no_kernel_Z (v : Vec) : undoZ (stepZ v) = scale 8 v := by
  funext i j s t q
  cases s <;> cases t <;> simp [undoZ,stepZ,scale,negIf] <;> omega

/-- K represents -i√10 times the endpoint matrix. -/
def K (G : Op) (v : Vec) : Vec := fun i j s t q =>
  if q then -10 * G v i j s t false else G v i j s t true

def half (G : Op) (v : Vec) := addV (scale 10 v) (K G v)
def pulse (v : Vec) := half B (half A v)
def output (a b : Bool) (v : Vec) := pulse (fault a b (pulse v))

def Linear (G : Op) :=
  (∀ u v, G (addV u v) = addV (G u) (G v)) ∧
  (∀ n v, G (scale n v) = scale n (G v))

theorem linear_A : Linear (K A) := by
  constructor
  · intro u v
    funext i j s t q
    cases s <;> cases q <;> simp [K,A,addV,negIf] <;> omega
  · intro n v
    funext i j s t q
    cases s <;> cases q <;>
      simp [K,A,scale,negIf,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem linear_B : Linear (K B) := by
  constructor
  · intro u v
    funext i j s t q
    cases t <;> cases q <;> simp [K,B,addV,negIf] <;> omega
  · intro n v
    funext i j s t q
    cases t <;> cases q <;>
      simp [K,B,scale,negIf,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem linear_fault (a b : Bool) : Linear (fault a b) := by
  constructor
  · intro u v
    funext i j s t q
    dsimp only [fault,addV,negIf]
    split <;> split <;> omega
  · intro n v
    funext i j s t q
    dsimp only [fault,scale,negIf]
    split <;> split <;> simp [Int.mul_neg]

theorem K_square_A (v : Vec) : K A (K A v) = scale (-100) v := by
  funext i j s t q
  cases s <;> cases q <;> simp [K,A,negIf,scale] <;> omega

theorem K_square_B (v : Vec) : K B (K B v) = scale (-100) v := by
  funext i j s t q
  cases t <;> cases q <;> simp [K,B,negIf,scale] <;> omega

theorem K_commute (v : Vec) : K A (K B v) = K B (K A v) := by
  funext i j s t q
  cases s <;> cases t <;> cases q <;> simp [K,A,B,negIf] <;> omega

def sign (a : Bool) : Int := if a then -1 else 1

theorem conjugate_A (a b : Bool) (v : Vec) :
    K A (fault a b v) = fault a b (scale (sign a) (K A v)) := by
  funext i j s t q
  cases a <;> cases s <;> cases q <;> cases h : b && t <;>
    simp only [K,A,fault,scale,negIf,sign,h] <;> simp <;> omega

theorem conjugate_B (a b : Bool) (v : Vec) :
    K B (fault a b v) = fault a b (scale (sign b) (K B v)) := by
  funext i j s t q
  cases b <;> cases t <;> cases q <;> cases h : a && s <;>
    simp only [K,B,fault,scale,negIf,sign,h] <;> simp <;> omega

/-- Two equal half pulses cancel on the reversed endpoint. On the
other endpoint they give the full parity-changing pulse. -/
def full (G : Op) (a : Bool) (v : Vec) :=
  if a then scale 200 v else scale 20 (K G v)

theorem echo_one (G F : Op) (a : Bool) (lin : Linear (K G)) (lf : Linear F)
    (square : ∀ v, K G (K G v) = scale (-100) v)
    (conj : ∀ v, K G (F v) = F (scale (sign a) (K G v))) (v : Vec) :
    half G (F (half G v)) = F (full G a v) := by
  unfold half
  rw [conj,← lf.2,← lf.1,lin.1,lin.2,square]
  apply congrArg F
  funext i j s t q
  cases a <;> simp [scale,addV,full,sign] <;> omega

theorem half_commute (v : Vec) : half B (half A v) = half A (half B v) := by
  unfold half
  rw [linear_A.1,linear_B.1,linear_A.2,linear_B.2,K_commute]
  funext i j s t q
  dsimp only [scale,addV]
  omega

theorem full_commute (a : Bool) (v : Vec) :
    full A a (half B v) = half B (full A a v) := by
  cases a <;> simp only [full,half,ite_true,Bool.false_eq_true,ite_false,
    linear_A.1,linear_B.2,linear_A.2,K_commute]
  all_goals funext i j s t q; dsimp only [scale,addV]; omega

theorem echo_pair (a b : Bool) (v : Vec) :
    output a b v = fault a b (full B b (full A a v)) := by
  unfold output pulse
  rw [half_commute v,echo_one A _ a linear_A (linear_fault a b) K_square_A
    (conjugate_A a b), full_commute, echo_one B _ b linear_B (linear_fault a b)
    K_square_B (conjugate_B a b)]

def Sector (p : Bool) (v : Vec) : Prop :=
  ∀ i j s t q, (i ^^ j) ≠ p → v i j s t q = 0

theorem sector_scale {p : Bool} {v : Vec} (h : Sector p v) (n : Int) :
    Sector p (scale n v) := by
  intro i j s t q k
  simp [scale,h i j s t q k]

theorem sector_fault {p : Bool} {v : Vec} (h : Sector p v) (a b : Bool) :
    Sector p (fault a b v) := by
  intro i j s t q k
  simp [fault,h i j _ _ _ k,negIf]

theorem sector_flip {p : Bool} {v : Vec} (h : Sector p v) :
    Sector (!p) (K A v) ∧ Sector (!p) (K B v) := by
  constructor <;> intro i j s t q k
  all_goals
    have l : ((!i) ^^ j) ≠ p := by revert k; cases i <;> cases j <;> cases p <;> decide
    have r : (i ^^ (!j)) ≠ p := by revert k; cases i <;> cases j <;> cases p <;> decide
    simp [K,A,B,h (!i) j _ _ _ l,h i (!j) _ _ _ r,negIf]

/-- Covers any initial state supported on even parity, including
arbitrary superpositions of the two even contact basis states. -/
theorem exact_parity (a b : Bool) {v : Vec} (h : Sector false v) :
    Sector (a ^^ b) (output a b v) := by
  rw [echo_pair]
  apply sector_fault
  cases a <;> cases b <;> simp only [full,ite_true,Bool.false_eq_true,ite_false] <;>
    apply sector_scale
  · exact (sector_flip (sector_scale (sector_flip h).1 _)).2
  · exact sector_scale (sector_flip h).1 _
  · exact (sector_flip (sector_scale h _)).2
  · exact sector_scale h _

/-- A controlled Z on one coefficient of the spare. -/
def cz (control spare : Bool) (x : Int) := negIf (control && spare) x

theorem two_controls (i j spare : Bool) (x : Int) :
    cz i spare (cz j spare x) = cz (i ^^ j) spare x := by
  cases i <;> cases j <;> cases spare <;> simp [cz,negIf]

def repaired (p spare : Bool) (v : Vec) : Vec := fun i j s t q =>
  cz i spare (cz j spare (cz p spare (v i j s t q)))

theorem matched_undo (p spare : Bool) {v : Vec} (h : Sector p v) :
    repaired p spare v = v := by
  funext i j s t q
  rw [repaired,two_controls]
  by_cases e : (i ^^ j) = p
  · rw [e]
    simp [cz,negIf]
    split <;> simp
  · simp [h i j s t q e,cz,negIf]

/-- Only the spare's matched Z fault is assumed. Coefficients may
depend on its basis bit and on any additional reference index. -/
theorem spare_restored {R : Type} (a b : Bool) (v : R → Bool → Vec)
    (h : ∀ r k, Sector false (v r k)) (r : R) (k : Bool) :
    repaired (a ^^ b) k (output a b (v r k)) = output a b (v r k) :=
  matched_undo _ _ (exact_parity a b (h r k))

def vacuum (s t : Bool) : Vec := fun i j u w q =>
  if i || j || q then 0 else if u = s ∧ w = t then 1 else 0

theorem vacuum_even (s t : Bool) : Sector false (vacuum s t) := by
  intro i j u w q e
  cases i <;> cases j <;> simp_all [vacuum]

def four (f : Bool → Bool → Int) :=
  f false false + f false true + f true false + f true true

/-- Every component of every contact marginal is preserved by the
spin fault. This includes cross terms for distinct input columns. -/
def contactEntry (u v : Vec) (i j k l q r : Bool) :=
  four fun s t => u i j s t q * v k l s t r

theorem contact_unchanged (a b : Bool) (u v : Vec) (i j k l q r : Bool) :
    contactEntry (fault a b u) (fault a b v) i j k l q r =
      contactEntry u v i j k l q r := by
  cases a <;> cases b <;> simp [contactEntry,four,fault,negIf,Int.neg_mul_neg] <;> omega

/-- Reduced spin matrix before a fault, one pair of real or imaginary
components at a time. The four input columns have equal weights. -/
def spinEntry (s t u w q r : Bool) :=
  four fun x y =>
    let v := pulse (vacuum x y)
    four fun i j => v i j s t q * v i j u w r

set_option maxHeartbeats 1000000 in
theorem mixed_marginal :
    ∀ s t u w : Bool,
      10 * spinEntry s t u w false false + spinEntry s t u w true true =
        (if s = u ∧ t = w then 400000 else 0) ∧
      spinEntry s t u w true false - spinEntry s t u w false true = 0 := by
  decide

def afterEntry (a b s t u w q r : Bool) :=
  four fun x y =>
    let v := fault a b (pulse (vacuum x y))
    four fun i j => v i j s t q * v i j u w r

set_option maxHeartbeats 2000000 in
/-- Divide both components by 4 × 10 × 200². Thus the spin
marginal after each fault remains the identity divided by four. -/
theorem mixed_after_fault :
    ∀ a b s t u w : Bool,
      10 * afterEntry a b s t u w false false + afterEntry a b s t u w true true =
        (if s = u ∧ t = w then 400000 else 0) ∧
      afterEntry a b s t u w true false - afterEntry a b s t u w false true = 0 := by
  decide

def vacancyNumerator (a b : Bool) :=
  four fun x y =>
    let v := fault a b (full B b (full A a (vacuum x y)))
    four fun s t =>
      let r := v false false s t false
      let k := v false false s t true
      10*r*r + k*k

/-- The common denominator is 4 × 10 × 40000². -/
theorem mixed_vacancy :
    ∀ a b : Bool, 100 * vacancyNumerator a b =
      (if a ^^ b then 0 else if a then 100 else 18) * 64000000000 := by
  decide

def inverseHalf (G : Op) (v : Vec) := addV (scale 10 v) (scale (-1) (K G v))

theorem half_recover (G : Op) (lin : Linear (K G))
    (square : ∀ v, K G (K G v) = scale (-100) v) (v : Vec) :
    inverseHalf G (half G v) = scale 200 v := by
  unfold inverseHalf half
  rw [lin.1,lin.2,square]
  funext i j s t q
  dsimp only [addV,scale]
  omega

theorem half_zero (G : Op) (lin : Linear (K G))
    (square : ∀ v, K G (K G v) = scale (-100) v)
    {v : Vec} (h : ∀ i j s t q, half G v i j s t q = 0) :
    ∀ i j s t q, v i j s t q = 0 := by
  have k : half G v = scale 0 v := by
    funext i j s t q
    simp [scale,h]
  have u := half_recover G lin square v
  rw [k,inverseHalf,lin.2] at u
  intro i j s t q
  have z := congrArg (fun w : Vec => w i j s t q) u
  simp [scale,addV] at z
  omega

/-- A nonzero post-fault midpoint array cannot represent two
different parities. This is a statement of disjointness. -/
theorem midpoint_disjoint {a b c d : Bool} {v w : Vec}
    (h : Sector false v) (k : Sector false w) (p : (a ^^ b) ≠ (c ^^ d))
    (eq : fault a b (pulse v) = fault c d (pulse w)) :
    ∀ i j s t q, fault a b (pulse v) i j s t q = 0 := by
  apply half_zero A linear_A K_square_A
  apply half_zero B linear_B K_square_B
  change ∀ i j s t q, output a b v i j s t q = 0
  have e : output a b v = output c d w := congrArg pulse eq
  intro i j s t q
  by_cases z : (i ^^ j) = (a ^^ b)
  · rw [e]
    exact exact_parity c d k i j s t q (fun r => p (z.symm.trans r))
  · exact exact_parity a b h i j s t q z

end PairParity
