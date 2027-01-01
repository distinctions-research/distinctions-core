module

public import Std

@[expose] public section

/-! # Joint repair

Statements about finite registers and integer matrix identities. All proofs
use the Lean kernel. The oscillator, spectral estimates, entropy inequalities
and infinite-volume dynamics are separate arguments in the paper and notes.
-/
namespace JointRepair

/-! ## A packet carries its own acknowledgement -/

structure Packet where
  u : Bool
  a : Bool
  b : Bool
  v : Bool
  m : Bool
  n : Bool
  deriving DecidableEq

def oldSide (p : Packet) := p.u ^^ p.a
def receipt (p : Packet) := true ^^ p.u ^^ p.a ^^ p.b ^^ p.v
def displayed (p : Packet) := (p.u ^^ p.m, p.v ^^ p.n)
def labels (p : Packet) := (p.a, p.b, oldSide p)
def close (p : Packet) : Packet :=
  ⟨p.u,p.a,p.b,!p.v,p.m ^^ oldSide p,p.n ^^ oldSide p⟩
def incoming (a b f g x : Bool) : Packet :=
  ⟨a ^^ x,a,b,b ^^ (!x),f ^^ a,g ^^ b⟩

theorem involution (p : Packet) : close (close p) = p := by
  obtain ⟨u,a,b,v,m,n⟩ := p
  cases u <;> cases a <;> cases v <;> cases m <;> cases n <;> rfl

theorem labels_fixed (p : Packet) : labels (close p) = labels p := rfl

theorem exactly_one_wrong (a b f g x : Bool) :
    let p := incoming a b f g x
    displayed p = (f ^^ x,g ^^ (!x)) ∧ receipt p = false := by
  cases a <;> cases b <;> cases f <;> cases g <;> cases x <;> decide

theorem closure (a b f g x : Bool) :
    let p := close (incoming a b f g x)
    displayed p = (f,g) ∧ labels p = (a,b,x) ∧ receipt p = true := by
  cases a <;> cases b <;> cases f <;> cases g <;> cases x <;> decide

theorem all_waiting (p : Packet) (h : receipt p = false) :
    incoming p.a p.b (p.m ^^ p.a) (p.n ^^ p.b) (oldSide p) = p := by
  obtain ⟨u,a,b,v,m,n⟩ := p
  cases u <;> cases a <;> cases b <;> cases v <;>
    first | contradiction | cases m <;> cases n <;> rfl

theorem toggles (p : Packet) : receipt (close p) = !(receipt p) := by
  obtain ⟨u,a,b,v,m,n⟩ := p
  cases u <;> cases a <;> cases b <;> cases v <;> rfl

def useIf (yes : Bool) (p : Packet) := if yes then close p else p

theorem two_receipts (p q : Packet) (hp : receipt p = false)
    (hq : receipt q = false) (yes : Bool) :
    (receipt (useIf yes p), receipt (useIf yes q)) = (yes,yes) := by
  cases yes <;> simp [useIf,toggles,hp,hq]

theorem full_coordinates (p : Packet) :
    let w := if receipt p then close p else p
    useIf (receipt p) (incoming w.a w.b (w.m ^^ w.a) (w.n ^^ w.b) (oldSide w)) = p := by
  cases h : receipt p
  · simpa [useIf] using all_waiting p h
  · have h' : receipt (close p) = false := by simp [toggles,h]
    simpa [useIf,involution] using congrArg close (all_waiting (close p) h')

/-! ## Three replacement sites

A mode is encoded by s with angle 2π s / 3. In these integers the sine
is in units √3/2, the cosine in units 1/2. The matrix identities below
give a separate check in the real position basis. -/
abbrev Site := Fin 3
def sine (k : Site) : Int := if k = 0 then 0 else if k = 1 then 1 else -1
def cosine (k : Site) : Int := if k = 0 then 2 else -1
def signed (k l : Site) : Int := if k = l then sine k else 0
def on (k l : Site) : Bool := decide (k ≠ 0 ∧ k = l)

theorem active_sum : ∀ k l : Site, k ≠ 0 → l ≠ 0 →
    sine k + sine l = 2 * signed k l := by decide

theorem all_modes : ∀ k l : Site,
    sine k + sine l - sine (k+l) = 3 * signed k l := by decide

theorem matched_derivatives : ∀ k l : Site, on k l = true →
    cosine k - cosine (k+l) = 0 ∧ cosine l - cosine (k+l) = 0 := by decide

theorem same_weight : ∀ k l : Site, k ≠ 0 → l ≠ 0 → cosine k = cosine l := by decide

theorem reverse_both : ∀ k l : Site,
    signed (k+k) (l+l) = -(signed k l) ∧ on (k+k) (l+l) = on k l := by decide

/- Real integer matrices. R sends site j to j+1. B is R minus transpose.
   D = B⊗I + I⊗B, so the normalized active comparison is D/(2√3). -/
abbrev Small := Site → Site → Int
def unit (i j : Site) : Int := if i = j then 1 else 0
def R (i j : Site) : Int := unit i (j+1)
def B (i j : Site) := R i j - R j i
def act (i j : Site) := 3 * unit i j - 1

def mul3 (A C : Small) (i j : Site) : Int :=
  A i 0 * C 0 j + A i 1 * C 1 j + A i 2 * C 2 j

theorem skew : ∀ i j : Site, B i j = -B j i := by decide
theorem rotation_square : ∀ i j : Site, mul3 B B i j = -act i j := by decide
theorem active_sector : ∀ i j : Site, mul3 act act i j = 3 * act i j := by decide

abbrev Joint := Site × Site
abbrev Large := Joint → Joint → Int
def tens (A C : Small) (p q : Joint) := A p.1 q.1 * C p.2 q.2
def D (p q : Joint) := tens B unit p q + tens unit B p q
def G (p q : Joint) := tens act act p q
def F (p q : Joint) := tens B B p q
def slice (A C : Large) (p q : Joint) (i : Site) : Int :=
  A p (i,0) * C (i,0) q + A p (i,1) * C (i,1) q + A p (i,2) * C (i,2) q
def mul9 (A C : Large) (p q : Joint) : Int :=
  slice A C p q 0 + slice A C p q 1 + slice A C p q 2
def trans (A : Large) (p q : Joint) := A q p

theorem joint_skew : ∀ i j k l : Site,
    let p := (i,j)
    let q := (k,l)
    trans D p q = -D p q := by decide
set_option maxHeartbeats 4000000
theorem joint_square : ∀ i j k l : Site,
    let p := (i,j)
    let q := (k,l)
    mul9 (trans D) D p q =
    tens act unit p q + tens unit act p q - 2 * F p q := by decide

/- G/9 projects onto the two active doublets. J/18 and K/18 select
   same and opposite signs inside that product. All normalizations
   are cleared before evaluation. -/
def J (p q : Joint) := G p q - 3 * F p q
def K (p q : Joint) := G p q + 3 * F p q
def L (p q : Joint) := D p q - (tens R R p q - tens R R q p)

theorem orthogonal_projectors : ∀ i j k l : Site,
    let p := (i,j)
    let q := (k,l)
    J p q = J q p ∧ K p q = K q p ∧
    mul9 J J p q = 18 * J p q ∧ mul9 K K p q = 18 * K p q ∧
    mul9 J K p q = 0 ∧ J p q + K p q = 2 * G p q := by decide

-- DᵀD/(2√3)² times the projector G/9 is precisely J/18.
def squareD (p q : Joint) :=
  tens act unit p q + tens unit act p q - 2 * F p q

theorem comparison_active : ∀ i j k l : Site,
    let p := (i,j)
    let q := (k,l)
    mul9 squareD G p q = 6 * J p q := by decide

-- The extension L/(3√3) also rejects a zero mode on either input.
theorem extended_comparison : ∀ i j k l : Site,
    let p := (i,j)
    let q := (k,l)
    mul9 D G p q = 6 * L p q ∧
    2 * mul9 (trans L) L p q = 3 * J p q := by decide

-- The real splitter C/(3√3) has input projection act/3 and output
-- projection J/18. C(p,k) is twice the cosine of 2π(p₁+p₂−k)/3.
def C (p : Joint) (k : Site) := cosine (p.1 + p.2 + k + k)
def splitSlice (a b r : Site) : Int :=
  C (r,0) a * C (r,0) b + C (r,1) a * C (r,1) b + C (r,2) a * C (r,2) b

theorem split_input : ∀ a b : Site,
    splitSlice a b 0 + splitSlice a b 1 + splitSlice a b 2 = 9 * act a b := by decide

theorem split_output : ∀ i j k l : Site,
    let p := (i,j)
    let q := (k,l)
    2 * (C p 0 * C q 0 + C p 1 * C q 1 + C p 2 * C q 2) = 3 * J p q := by decide

-- The real three-legged difference tensor T/3 of Scattering.md.
def term (a : Site) (p : Joint) (k : Site) :=
  B a k * B p.1 k * B p.2 k
def T (a : Site) (p : Joint) := term a p 0 + term a p 1 + term a p 2

theorem tensor_fusion : ∀ i j k l : Site,
    let p := (i,j)
    let q := (k,l)
    2 * (T 0 p * T 0 q + T 1 p * T 1 q + T 2 p * T 2 q) = J p q := by decide

/-! ## Energy bookkeeping for an arbitrary finite row list -/

def paired : List Nat → Nat
  | [] => 0
  | x::xs => x/2 + paired xs

def singles : List Nat → Nat
  | [] => 0
  | x::xs => x%2 + singles xs

theorem row_identity (rows : List Nat) :
    rows.sum = 2 * paired rows + singles rows := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.sum_cons,paired,singles]
    omega

theorem exposed_at_most_rows (rows : List Nat) :
    singles rows ≤ rows.length := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.length_cons,singles]
    omega

-- Arbitrary integral energy units. A common denominator also permits
-- commensurable fees. No approximation or spectral claim is encoded here.
theorem energy_form (N P Q Δ U : Int) (h : N = 2 * P + Q) :
    Δ * N - U * P = (2 * Δ - U) * P + Δ * Q := by
  rw [h, Int.mul_add, ← Int.mul_assoc, Int.mul_comm Δ 2, Int.sub_mul]
  omega

theorem matched_iff (N P Q Δ U : Int) (h : N = 2 * P + Q) (hp : 0 < P) :
    Δ * N - U * P = Δ * Q ↔ U = 2 * Δ := by
  rw [energy_form _ _ _ _ _ h]
  constructor
  · intro e
    have z : (2 * Δ - U) * P = 0 := by omega
    rcases Int.mul_eq_zero.mp z with a|b <;> omega
  · intro e
    rw [e,Int.sub_self,Int.zero_mul,Int.zero_add]

theorem add_pair_cost (N P Δ U : Int) :
    Δ * (N+2) - U * (P+1) - (Δ*N-U*P) = 2*Δ-U := by
  rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_comm Δ 2]
  omega
-- A strict accuracy window smaller than one common energy unit per
-- completed pair already forces exact equality for integral fees.
theorem narrow_window (N P Q Δ U : Int) (h : N = 2 * P + Q) (hp : 0 < P)
    (lo : -P < Δ*N - U*P - Δ*Q) (hi : Δ*N - U*P - Δ*Q < P) :
    U = 2 * Δ := by
  rw [energy_form _ _ _ _ _ h] at lo hi
  by_cases a : 2*Δ - U ≥ 1
  · have e := Int.mul_le_mul_of_nonneg_right a (show 0 ≤ P by omega)
    rw [Int.one_mul] at e
    omega
  · by_cases b : 2*Δ - U ≤ -1
    · have e := Int.mul_le_mul_of_nonneg_right b (show 0 ≤ P by omega)
      rw [Int.neg_mul,Int.one_mul] at e
      omega
    · omega

/-! ## The two alternatives of a repair diamond

The coordinates are lower, first branch, second branch, upper.
The two actual current operators are i times the real skew maps j1,j2.
The restricted anticommutator on the branches has a plus eigenvector
that reaches the upper endpoint and a minus eigenvector that cannot. -/

abbrev Quad := Int × Int × Int × Int
def j1 (a b : Int) (v : Quad) : Quad :=
  let (w,x,y,z) := v
  (a*x,-(a*w),b*z,-(b*y))
def j2 (a b : Int) (v : Quad) : Quad :=
  let (w,x,y,z) := v
  (a*y,b*z,-(a*w),-(b*x))
def currentPair (a b : Int) (v : Quad) : Int × Int :=
  let (_,x,y,_) := j1 a b (j2 a b v)
  let (_,u,w,_) := j2 a b (j1 a b v)
  (-(x+u),-(y+w))
def upper (b : Int) (x y : Int) := b*x+b*y

theorem anticommutator (a b x y : Int) :
    currentPair a b (0,x,y,0) = ((a*a+b*b)*y,(a*a+b*b)*x) := by
  simp only [currentPair,j1,j2,Int.add_mul,Int.mul_assoc,Int.mul_neg]
  apply Prod.ext <;> dsimp <;> omega

theorem diamond_dark (a b x : Int) :
    currentPair a b (0,x,-x,0) = (-((a*a+b*b)*x),(a*a+b*b)*x) ∧
    upper b x (-x) = 0 := by
  simp [anticommutator,upper,Int.mul_neg] <;> omega

theorem diamond_bright (a b x : Int) :
    currentPair a b (0,x,x,0) = ((a*a+b*b)*x,(a*a+b*b)*x) ∧
    upper b x x = 2 * (b*x) := by
  rw [anticommutator]
  exact ⟨rfl,by unfold upper; omega⟩

theorem dark_iff (b x y : Int) (hb : b ≠ 0) :
    upper b x y = 0 ↔ x = -y := by
  unfold upper
  rw [← Int.mul_add,Int.mul_eq_zero]
  omega

/-! ## Two controls that look identical to one reader
J/36 and K/36 are the normalized aligned and opposed mixtures.
The diagonal is 1/9 in each and either reduction is act/6. -/
def leftRed (A : Large) (i k : Site) :=
  A (i,0) (k,0) + A (i,1) (k,1) + A (i,2) (k,2)
def rightRed (A : Large) (i k : Site) :=
  A (0,i) (0,k) + A (1,i) (1,k) + A (2,i) (2,k)

theorem same_positions : ∀ i j : Site, J (i,j) (i,j) = 4 ∧
    K (i,j) (i,j) = 4 := by decide

theorem indistinguishable : ∀ i k : Site,
    leftRed J i k = 6 * act i k ∧ leftRed K i k = 6 * act i k ∧
    rightRed J i k = 6 * act i k ∧ rightRed K i k = 6 * act i k := by decide

theorem opposite_response : ∀ i j k l : Site,
    let p := (i,j)
    let q := (k,l)
    mul9 squareD J p q = 12 * J p q ∧ mul9 squareD K p q = 0 := by decide

/- For a strict partition written shortest row first, the unmatched
   rows satisfy a quadratic bound in terms of completed area. -/
def strictFrom (n : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => n ≤ x ∧ strictFrom (x+1) xs

theorem triangle (n : Nat) (rows : List Nat) (h : strictFrom n rows) :
    rows.length * (rows.length + 2*n) ≤ 2 * rows.sum + rows.length := by
  induction rows generalizing n with
  | nil => simp
  | cons x xs ih =>
    have nh := h.1
    have k := ih (x+1) h.2
    have b := Nat.mul_le_mul_left xs.length (Nat.mul_le_mul_left 2 nh)
    simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.add_mul,
      Nat.one_mul,Nat.mul_one,Nat.mul_assoc] at k b ⊢
    omega

theorem single_bound (rows : List Nat) (h : strictFrom 1 rows) :
    singles rows * (singles rows + 1) ≤ 2 * rows.sum := by
  have u := exposed_at_most_rows rows
  have z := Nat.mul_le_mul u (Nat.add_le_add_right u 1)
  have t := triangle 1 rows h
  simp only [Nat.mul_one,Nat.mul_add,Nat.mul_succ] at t z ⊢
  omega
end JointRepair
