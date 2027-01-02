module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
An exchange-symmetric command on the two binary receipts.
The ordered symbols name coordinates only. Symmetry is a hypothesis on the map.
-/
@[expose] public section
namespace ExchangeCube

/-- E = 00, L = 10, R = 01, B = 11. -/
inductive Q where
  | E | L | R | B
  deriving Fintype, DecidableEq

open Q

def swap : Q → Q
  | L => R
  | R => L
  | q => q

def weight : Q → ℕ
  | E => 0
  | B => 2
  | _ => 1

def table (e l r b : Q) : Q → Q
  | E => e
  | L => l
  | R => r
  | B => b

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem table_test : ∀ e l r b : Q,
    (∀ x, table e l r b (swap x) = swap (table e l r b x)) →
    (∀ x, table e l r b (table e l r b (table e l r b x)) = x) →
    ∀ x, table e l r b x = x := by decide +kernel

/-- Neither injectivity nor number conservation is needed in the classical obstruction. -/
theorem classical (f : Q → Q) (s : ∀ x, f (swap x) = swap (f x))
    (c : ∀ x, f (f (f x)) = x) : f = id := by
  have e : table (f E) (f L) (f R) (f B) = f := by
    funext x; cases x <;> rfl
  have t := table_test (f E) (f L) (f R) (f B)
  rw [e] at t
  exact funext (t s c)

noncomputable section

abbrev Op := Q → Q → ℂ

def mul (A D : Op) : Op := fun i j =>
  A i E * D E j + A i L * D L j + A i R * D R j + A i B * D B j
def adj (A : Op) : Op := fun i j => star (A j i)
def one : Op := fun i j => if i = j then 1 else 0

def Symm (A : Op) : Prop := ∀ x y, A (swap x) (swap y) = A x y
def Charge (A : Op) : Prop := ∀ x y, weight x ≠ weight y → A x y = 0
def Fixed (A : Op) : Prop := A E E = 1 ∧ A B B = 1
def Cube (A : Op) : Prop := mul (mul A A) A = one
def Unitary (A : Op) : Prop := mul (adj A) A = one ∧ mul A (adj A) = one

def block (a b : ℂ) : Op
  | E, E | B, B => 1
  | L, L | R, R => a
  | L, R | R, L => b
  | _, _ => 0

/-- u is the eigenvalue on (10 + 01) and v on (10 - 01). -/
def spectral (u v : ℂ) : Op := block ((u+v)/2) ((u-v)/2)

theorem block_shape (A : Op) (s : Symm A) (h : Charge A) (f : Fixed A) :
    A = block (A L L) (A L R) := by
  funext x y
  cases x <;> cases y
  all_goals first | rfl | exact f.1 | exact f.2 | exact s L L | exact s L R | exact h _ _ (by decide)

theorem spectral_shape (A : Op) (s : Symm A) (h : Charge A) (f : Fixed A) :
    A = spectral (A L L + A L R) (A L L - A L R) := by
  unfold spectral
  convert block_shape A s h f using 2 <;> ring

theorem spectral_symm (u v : ℂ) : Symm (spectral u v) := by
  intro i j; cases i <;> cases j <;> rfl

theorem spectral_charge (u v : ℂ) : Charge (spectral u v) := by
  intro i j h
  cases i <;> cases j <;> first | rfl | exact False.elim (h rfl)

theorem spectral_fixed (u v : ℂ) : Fixed (spectral u v) := ⟨rfl, rfl⟩

theorem spectral_mul (u v r s : ℂ) :
    mul (spectral u v) (spectral r s) = spectral (u*r) (v*s) := by
  funext i j
  cases i <;> cases j <;> simp [mul, spectral, block] <;> ring

theorem spectral_adj (u v : ℂ) :
    adj (spectral u v) = spectral (star u) (star v) := by
  funext i j
  cases i <;> cases j <;> simp [adj, spectral, block, star_div₀]

theorem spectral_one (u v : ℂ) : spectral u v = one ↔ u = 1 ∧ v = 1 := by
  constructor
  · intro h
    have a : (u+v)/2 = 1 := congrFun (congrFun h L) L
    have b : (u-v)/2 = 0 := congrFun (congrFun h L) R
    constructor
    · linear_combination a + b
    · linear_combination a - b
  · rintro ⟨rfl,rfl⟩
    funext i j
    cases i <;> cases j <;> norm_num [spectral,block,one]

theorem spectral_cube (u v : ℂ) : Cube (spectral u v) ↔ u^3 = 1 ∧ v^3 = 1 := by
  unfold Cube
  rw [spectral_mul, spectral_mul, spectral_one, pow_succ, pow_succ v, sq, sq]

def k : ℂ := Complex.I * (Real.sqrt 3 : ℂ)
def w : ℂ := (-1+k)/2
def z : ℂ := (-1-k)/2

theorem k_sq : k^2 = -3 := by
  unfold k
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem k_star : star k = -k := by simp [k, Complex.star_def]

theorem w_cube : w^3 = 1 := by
  unfold w
  linear_combination ((k-3)/8) * k_sq

theorem z_cube : z^3 = 1 := by
  unfold z
  linear_combination ((-k-3)/8) * k_sq

theorem w_star : star w = z := by simp [w,z,k_star,star_div₀,sub_eq_add_neg]
theorem z_star : star z = w := by rw [← w_star, star_star]

theorem w_z : w*z = 1 := by
  unfold w z
  linear_combination (-1/4 : ℂ) * k_sq

theorem roots (u : ℂ) (h : u^3 = 1) : u = 1 ∨ u = w ∨ u = z := by
  have t : (u-1)*((u-w)*(u-z)) = 0 := by
    unfold w z
    linear_combination h - ((u-1)/4) * k_sq
  simpa only [mul_eq_zero, sub_eq_zero] using t

theorem cube_modulus (u : ℂ) (h : u^3 = 1) : u * star u = 1 := by
  rcases roots u h with rfl | rfl | rfl
  · simp
  · rw [w_star, w_z]
  · rw [z_star,mul_comm,w_z]

theorem cube_unitary (A : Op) (s : Symm A) (h : Charge A) (f : Fixed A) (c : Cube A) :
    Unitary A := by
  rw [spectral_shape A s h f] at c ⊢
  obtain ⟨p,q⟩ := (spectral_cube _ _).mp c
  unfold Unitary
  rw [spectral_adj,spectral_mul,spectral_mul,spectral_one,spectral_one]
  exact ⟨⟨by rw [mul_comm]; exact cube_modulus _ p, by rw [mul_comm]; exact cube_modulus _ q⟩,
    cube_modulus _ p,cube_modulus _ q⟩


theorem mixing_probability (A : Op) (s : Symm A) (h : Charge A) (f : Fixed A)
    (c : Cube A) (m : A L R ≠ 0) : A L R * star (A L R) = 3/4 := by
  obtain ⟨u,v,e⟩ : ∃ u v, A = spectral u v := ⟨_,_,spectral_shape A s h f⟩
  rw [e] at c m ⊢
  obtain ⟨p,q⟩ := (spectral_cube _ _).mp c
  change (u-v)/2 ≠ 0 at m
  change (u-v)/2 * star ((u-v)/2) = 3/4
  rcases roots u p with rfl | rfl | rfl <;> rcases roots v q with rfl | rfl | rfl
  all_goals try exact False.elim (m (by rw [sub_self,zero_div]))
  all_goals simp only [star_div₀, star_sub, star_one, star_ofNat, w_star, z_star]
  all_goals unfold w z
  all_goals first | linear_combination (-1/4 : ℂ) * k_sq | linear_combination (-1/16 : ℂ) * k_sq

def gate : Op := spectral w z

theorem gate_block : gate = block (-1/2) (k/2) := by
  unfold gate spectral w z
  congr 1 <;> ring

theorem gate_cube : Cube gate := (spectral_cube w z).mpr ⟨w_cube,z_cube⟩

theorem gate_unitary : Unitary gate :=
  cube_unitary gate (spectral_symm _ _) (spectral_charge _ _) (spectral_fixed _ _) gate_cube

theorem gate_mixes : gate L R ≠ 0 := by
  rw [gate_block]
  change k/2 ≠ 0
  intro h
  have p : k = 0 := by linear_combination 2*h
  have q := k_sq
  rw [p] at q
  norm_num at q


/-! The second variant preserves agreement, and sign reversal is the inverse. -/

def rev : Q → Q
  | E => B
  | B => E
  | L => R
  | R => L

def equal : Q → Bool
  | E | B => true
  | L | R => false

def Preserves (F : Op) : Prop := ∀ i j, equal i ≠ equal j → F i j = 0

def reverse (F : Op) : Op := fun i j => F (rev i) (rev j)

structure Law (F : Op) : Prop where
  sectors : Preserves F
  exchange : Symm F
  reversal : reverse F = adj F
  reciprocal : mul F F = adj F
  period : Cube F

def pair (a b c d : ℂ) : Op
  | E,E => a
  | E,B => b
  | B,E => c
  | B,B => d
  | L,L | R,R => 1
  | _,_ => 0

theorem pair_mul (a b c d p q r s : ℂ) :
    mul (pair a b c d) (pair p q r s) =
    pair (a*p+b*r) (a*q+b*s) (c*p+d*r) (c*q+d*s) := by
  funext i j
  cases i <;> cases j <;> simp [mul,pair]

theorem opposite_row (F : Op) (H : Law F) (i : Q) (e : equal i = false) (j : Q) :
    F i j = one i j := by
  have r : ∀ t, adj F i t = F i t := by
    intro t
    rw [← H.reversal]
    by_cases k : equal t = false
    · have m : rev i = swap i := by cases i <;> first | rfl | contradiction
      have n : rev t = swap t := by cases t <;> first | rfl | contradiction
      unfold reverse
      rw [m,n,H.exchange]
    · have h : equal (rev i) ≠ equal (rev t) := by
        have l : ∀ x, equal (rev x) = equal x := by intro x; cases x <;> rfl
        rw [l,l,e]
        exact Ne.symm k
      unfold reverse
      rw [H.sectors _ _ h,H.sectors _ _ (by rw [e]; exact Ne.symm k)]
  have u : mul (adj F) F = one := by rw [← H.reciprocal]; exact H.period
  calc F i j = adj F i j := (r _).symm
       _ = mul F F i j := by rw [H.reciprocal]
       _ = mul (adj F) F i j := by simp only [mul,r]
       _ = one i j := by rw [u]

theorem pair_shape (F : Op) (H : Law F) :
    F = pair (F E E) (F E B) (F B E) (F B B) := by
  funext i j
  cases i <;> cases j <;>
    first | rfl | exact H.sectors _ _ (by decide) | exact opposite_row F H _ rfl _

theorem pair_constraints (a b c d : ℂ) (H : Law (pair a b c d)) :
    d = star a ∧ star b = b ∧ c = -b ∧ a*d+b^2 = 1 ∧
      ((a=1 ∧ b=0 ∧ d=1) ∨ a+d = -1) := by
  have s := H.reversal
  have da : d = star a := congrFun (congrFun s E) E
  have br : b = star b := congrFun (congrFun s B) E
  have u := H.reciprocal.trans s.symm
  rw [pair_mul] at u
  have aa : a*a+b*c = d := congrFun (congrFun u E) E
  have bb : a*b+b*d = c := congrFun (congrFun u E) B
  have cc : c*a+d*c = b := congrFun (congrFun u B) E
  have dd : c*b+d*d = a := congrFun (congrFun u B) B
  have t := H.period
  unfold Cube at t
  have ru : mul (pair a b c d) (pair a b c d) = pair d c b a := by
    rw [pair_mul, aa, bb, cc, dd]
  rw [ru,pair_mul] at t
  have ab : b*a+a*c = 0 := congrFun (congrFun t B) E
  have db : d*b+c*d = 0 := congrFun (congrFun t E) B
  have det : b*b+a*d = 1 := congrFun (congrFun t B) B
  have cb : c = -b := by
    by_contra n
    have nb : b+c ≠ 0 := by
      intro h
      apply n
      linear_combination h
    have ax := (mul_eq_zero.mp (show a*(b+c) = 0 by linear_combination ab)).resolve_right nb
    have dx := (mul_eq_zero.mp (show d*(b+c) = 0 by linear_combination db)).resolve_right nb
    apply nb
    rw [ax,dx] at cc bb
    linear_combination -bb-cc
  refine ⟨da,br.symm,cb,by linear_combination det,?_⟩
  rw [cb] at aa bb dd
  have p : (a+d-2)*(a+d+1) = 0 := by linear_combination aa + dd + 2*det
  rcases mul_eq_zero.mp p with l|r
  · have y : b = 0 := by linear_combination (bb - b*l)/3
    have x : (a-d)*(a+d+1) = 0 := by linear_combination aa - dd
    have v : a-d = 0 := by linear_combination (x-(a-d)*l)/3
    exact Or.inl ⟨by linear_combination (l + v)/2, y, by linear_combination (l - v)/2⟩
  · exact Or.inr (by linear_combination r)


def rt : ℂ := (Real.sqrt 3 : ℂ)
theorem rt_sq : rt^2 = 3 := by
  unfold rt
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem rt_star : star rt = rt := by simp [rt,Complex.star_def]

def generator (F : Op) : Op := fun i j => (-k/3)*(F i j - adj F i j)

theorem reciprocal_k : (-k/3)*k = 1 := by linear_combination (-1/3 : ℂ)*k_sq

def pauli (x y : ℂ) : Op
  | E,E => x
  | E,B => -Complex.I*y
  | B,E => Complex.I*y
  | B,B => -x
  | _,_ => 0

theorem identity_pair : pair 1 0 0 1 = one := by
  funext i j
  cases i <;> cases j <;> rfl

theorem active_pair (a b c d : ℂ) (H : Law (pair a b c d)) (n : pair a b c d ≠ one) :
    d = star a ∧ star b = b ∧ c = -b ∧ a*d+b^2 = 1 ∧ a+d = -1 := by
  obtain ⟨p,q,r,s,t⟩ := pair_constraints _ _ _ _ H
  refine ⟨p,q,r,s,t.resolve_left ?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  rw [r] at n
  apply n
  simpa using identity_pair

theorem generator_shape (F : Op) (H : Law F) (n : F ≠ one) :
    ∃ x y : ℂ, star x = x ∧ star y = y ∧ x^2+y^2=1 ∧ generator F = pauli x y := by
  obtain ⟨a,b,c,d,h⟩ : ∃ a b c d, F = pair a b c d := ⟨_,_,_,_,pair_shape F H⟩
  subst F
  obtain ⟨da,br,cb,det,tr⟩ := active_pair _ _ _ _ H n
  refine ⟨(-k/3)*(a-d),2*rt*b/3,?_,?_,?_,?_⟩
  · rw [da,star_mul,star_sub,star_star,star_div₀,star_neg,k_star,star_ofNat]
    ring
  · rw [star_div₀,star_mul,star_mul,star_ofNat,star_ofNat,rt_star,br]
    ring
  · linear_combination ((a-d)^2/9)*k_sq + (4*b^2/9)*rt_sq +
      (4/3 : ℂ)*det - ((a+d-1)/3)*tr
  · unfold generator
    rw [← H.reversal,cb]
    funext i j
    cases i <;> cases j <;> simp [reverse,rev,pair,pauli,k,rt] <;> ring

theorem real_case (F : Op) (H : Law F) (n : F ≠ one) (r : star (F E E) = F E E) :
    ∃ b : ℂ, F = pair (-1/2) b (-b) (-1/2) ∧ (b = rt/2 ∨ b = -rt/2) := by
  obtain ⟨a,b,c,d,h⟩ : ∃ a b c d, F = pair a b c d := ⟨_,_,_,_,pair_shape F H⟩
  subst F
  obtain ⟨da,_,cb,det,tr⟩ := active_pair _ _ _ _ H n
  change star a = a at r
  have ax : a = -1/2 := by linear_combination (tr-da-r)/2
  have dx : d = -1/2 := by linear_combination (tr+da+r)/2
  refine ⟨b, by rw [ax,cb,dx], ?_⟩
  have p : b^2 = (rt/2)^2 := by
    rw [ax,dx] at det
    linear_combination det - rt_sq/4
  simpa only [neg_div] using (sq_eq_sq_iff_eq_or_eq_neg.mp p)

def turn (b : ℂ) : Op := pair (-1/2) b (-b) (-1/2)

theorem turn_law (b : ℂ) (t : b^2=3/4) (r : star b = b) : Law (turn b) := by
  have u : mul (turn b) (turn b) = turn (-b) := by
    unfold turn
    rw [pair_mul]
    congr 1 <;> first | ring1 | linear_combination -t
  have a : turn (-b) = adj (turn b) := by
    funext i j
    cases i <;> cases j <;> simp [turn,pair,adj,r,star_div₀]
  refine ⟨?_,?_,?_,u.trans a,?_⟩
  · intro i j h
    cases i <;> cases j <;> first | rfl | exact False.elim (h rfl)
  · intro i j
    cases i <;> cases j <;> rfl
  · rw [← a]
    funext i j
    cases i <;> cases j <;> simp [reverse,rev,turn,pair]
  · unfold Cube
    rw [u,← identity_pair]
    unfold turn
    rw [pair_mul]
    congr 1 <;> first | ring1 | linear_combination t

theorem turn_generator (b : ℂ) (h : Law (turn b)) :
    generator (turn b) = pauli 0 (2*rt*b/3) := by
  unfold generator
  rw [← h.reversal]
  funext i j
  cases i <;> cases j <;> simp [reverse,rev,pair,pauli,k,rt,turn] <;> ring

theorem turn_exists : Law (turn (rt/2)) ∧ generator (turn (rt/2)) = pauli 0 1 := by
  have h := turn_law (rt/2) (by linear_combination rt_sq/4)
    (by rw [star_div₀,rt_star,star_ofNat])
  exact ⟨h,by rw [turn_generator _ h,show 2*rt*(rt/2)/3=1 by linear_combination rt_sq/3]⟩


theorem mul_assoc_op (A D F : Op) : mul (mul A D) F = mul A (mul D F) := by
  funext i j
  simp only [mul]
  ring

theorem reciprocal_of_unitary (F : Op) (u : Unitary F) (p : Cube F) :
    mul F F = adj F := by
  have q : mul one F = F := by
    funext i j; cases i <;> simp [mul,one]
  have r : mul (adj F) one = adj F := by
    funext i j; cases j <;> simp [mul,one]
  unfold Cube at p
  have a := congrArg (mul (adj F)) p
  rwa [← mul_assoc_op,← mul_assoc_op,u.1,q,r] at a

theorem law_unitary (F : Op) (H : Law F) : Unitary F := by
  unfold Unitary
  rw [← H.reciprocal, ← mul_assoc_op]
  exact ⟨H.period,H.period⟩

def hop : Op
  | L,R | R,L => 1
  | _,_ => 0

theorem gate_hop : generator gate = hop := by
  have g : adj gate = block (-1/2) (-k/2) := by
    rw [gate_block]
    funext i j
    cases i <;> cases j <;> simp [adj,block,star_div₀,k_star]
  unfold generator
  rw [g,gate_block]
  funext i j
  cases i <;> cases j <;> simp [block,hop] <;> linear_combination -k_sq/3

/-- Flip one of the two sites. The Boolean says which site is flipped. -/
def flip : Bool → Q → Q
  | true, E => L
  | true, L => E
  | true, R => B
  | true, B => R
  | false, E => R
  | false, R => E
  | false, L => B
  | false, B => L

/-- Give a factor of i to occupation on the unflipped site. -/
def phase : Bool → Q → ℂ
  | true, R | true, B | false, L | false, B => Complex.I
  | _,_ => 1

def change (t : Bool) (F : Op) : Op := fun i j =>
  star (phase t i) * F (flip t i) (flip t j) * phase t j

theorem stagger (t : Bool) :
    change t (pauli 0 1) = hop := by
  funext i j
  cases t <;> cases i <;> cases j <;>
    simp [change,pauli,flip,phase,hop,Complex.star_def,Complex.I_mul_I]

/-- One-excitation entries of a two-site operator annihilating 00. -/
def entry {V : Type} [DecidableEq V] (F : Op) (a b x y : V) : ℂ :=
  if x = a then (if y = a then F L L else if y = b then F L R else 0)
  else if x = b then (if y = a then F R L else if y = b then F R R else 0)
  else 0

theorem entry_hop {V : Type} [DecidableEq V] (a b x y : V) (h : a ≠ b) :
    entry hop a b x y = if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0 := by
  by_cases p : x = a
  · subst x
    by_cases q : y = a
    · subst y
      simp [entry,hop,h]
    · simp [entry,hop,h,q]
  · by_cases r : x = b
    · subst x
      by_cases q : y = a
      · subst y
        simp [entry,hop,h,h.symm]
      · simp [entry,hop,h.symm,q]
    · simp [entry,p,r]

theorem edge_sum {V T : Type} [DecidableEq V] (edges : Finset T)
    (left right : T → V) (h : ∀ i ∈ edges, left i ≠ right i)
    (t : T → Bool) (wgt : T → ℂ) (x y : V) :
    (∑ i ∈ edges, wgt i * entry (change (t i) (generator (turn (rt/2))))
        (left i) (right i) x y) =
    ∑ i ∈ edges, if (x = left i ∧ y = right i) ∨ (x = right i ∧ y = left i)
      then wgt i else 0 := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [turn_exists.2,stagger,entry_hop _ _ _ _ (h i hi)]
  split <;> simp


def fromAxis (x y : ℂ) : Op :=
  pair ((-1+k*x)/2) (rt*y/2) (-(rt*y/2)) ((-1-k*x)/2)

theorem build_axis (x y : ℂ) (sx : star x = x) (sy : star y = y) (u : x^2+y^2=1) :
    Law (fromAxis x y) ∧ generator (fromAxis x y) = pauli x y := by
  let a := (-1+k*x)/2
  let b := rt*y/2
  let d := (-1-k*x)/2
  have tr : a+d = -1 := by unfold a d; ring
  have det : a*d+b^2=1 := by
    unfold a d b
    linear_combination -(x^2/4)*k_sq + (y^2/4)*rt_sq + (3/4 : ℂ)*u
  have s : star a = d := by
    unfold a d
    rw [star_div₀,star_add,star_neg,star_one,star_mul,sx,k_star,star_ofNat]
    ring
  have v : star d = a := by rw [← s,star_star]
  have r : star b = b := by unfold b; rw [star_div₀,star_mul,sy,rt_star,star_ofNat]; ring
  have revp : reverse (pair a b (-b) d) = pair d (-b) b a := by
    funext i j
    cases i <;> cases j <;> rfl
  have ad : adj (pair a b (-b) d) = pair d (-b) b a := by
    funext i j
    cases i <;> cases j <;> simp [adj,pair,s,v,r]
  have prod : mul (pair a b (-b) d) (pair a b (-b) d) = pair d (-b) b a := by
    rw [pair_mul]
    congr 1
    · linear_combination (a-1)*tr-det
    · linear_combination b*tr
    · linear_combination -b*tr
    · linear_combination (d-1)*tr-det
  change Law (pair a b (-b) d) ∧ generator (pair a b (-b) d) = pauli x y
  refine ⟨⟨?_,?_,revp.trans ad.symm,prod.trans ad.symm,?_⟩,?_⟩
  · intro i j h
    cases i <;> cases j <;> first | rfl | exact False.elim (h rfl)
  · intro i j
    cases i <;> cases j <;> rfl
  · unfold Cube
    rw [prod,← identity_pair,pair_mul]
    congr 1 <;> first | ring1 | linear_combination det
  · unfold generator
    rw [ad]
    funext i j
    cases i <;> cases j <;> simp [pair,pauli,a,b,d]
    all_goals first | linear_combination -(x/3)*k_sq | linear_combination (x/3)*k_sq |
      (rw [show k = Complex.I*rt from rfl]; linear_combination (Complex.I*y/3) * rt_sq) |
      (rw [show k = Complex.I*rt from rfl]; linear_combination -(Complex.I*y/3) * rt_sq)

def potential (t : Bool) : Op
  | L,L => if t then 1 else -1
  | R,R => if t then -1 else 1
  | _,_ => 0

theorem stagger_axis (t : Bool) (x y : ℂ) (i j : Q) :
    change t (pauli x y) i j = x * potential t i j + y * hop i j := by
  cases t <;> cases i <;> cases j <;>
    simp [change,pauli,flip,phase,hop,potential,Complex.star_def]
  all_goals first | linear_combination x*Complex.I_sq | linear_combination -x*Complex.I_sq |
    linear_combination y*Complex.I_sq | linear_combination -y*Complex.I_sq


theorem conversion (F : Op) (H : Law F) (n : F ≠ one) (x y : ℂ)
    (g : generator F = pauli x y) :
    F E B * star (F E B) = 3*y^2/4 := by
  obtain ⟨a,b,c,d,h⟩ : ∃ a b c d, F = pair a b c d := ⟨_,_,_,_,pair_shape F H⟩
  subst F
  obtain ⟨_,br,cb,_,_⟩ := active_pair _ _ _ _ H n
  have q := congrFun (congrFun g E) B
  unfold generator at q
  rw [← H.reversal] at q
  change (-k/3)*(b-c) = -Complex.I*y at q
  rw [cb] at q
  change b * star b = 3*y^2/4
  rw [br]
  have p := congrArg (fun z : ℂ => z^2) q
  linear_combination -(3/4 : ℂ)*p + (b^2/3)*k_sq - (3*y^2/4)*Complex.I_sq

end
end ExchangeCube
