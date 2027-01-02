module

public import Std

@[expose] public section

namespace Distinctions.C28
variable {V : Type}

def total : List V → (V → Rat) → Rat
  | [], _ => 0
  | i::is, f => f i + total is f

theorem total_constant (is : List V) (c : Rat) :
    total is (fun _ => c) = (is.length : Rat) * c := by
  induction is with
  | nil => simp [total]
  | cons i is ih => rw [total,ih,List.length_cons]; grind

theorem total_add (is : List V) (f g : V → Rat) :
    total is (fun i => f i + g i) = total is f + total is g := by
  induction is with
  | nil => simp [total]; grind
  | cons i is ih => simp only [total,ih]; grind

theorem total_sub (is : List V) (f g : V → Rat) :
    total is (fun i => f i - g i) = total is f - total is g := by
  induction is with
  | nil => simp [total]; grind
  | cons i is ih => simp only [total,ih]; grind

theorem total_mul (is : List V) (f : V → Rat) (c : Rat) :
    total is (fun i => c * f i) = c * total is f := by
  induction is with
  | nil => simp [total]
  | cons i is ih => simp only [total,ih]; grind

theorem total_mono (is : List V) (f g : V → Rat)
    (h : ∀ i ∈ is, f i ≤ g i) : total is f ≤ total is g := by
  induction is with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [total]
    grind


-- The scalar hit law and the relation between excess and spin.
theorem spin_sum (n j k : Rat) (h : n=2*j+2*k) :
    (n/2*(n/2+1)-j*(j+1))/2=k*(2*j+k+1)/2 := by grind

theorem retirement (n j k : Rat) (h : n=2*j+2*k) :
    n-2=2*j+2*(k-1) := by grind

theorem admission (n j k : Rat) (h : n=2*j+2*k) :
    n+2=2*j+2*(k+1) := by grind

theorem fair_scale (x : Rat) :
    (x-1)/2 + (x+1)/2=x := by grind

theorem fair_clock (x l : Rat) :
    1+((x-1)*(l-(x-1))+(x+1)*(l-(x+1)))/2 = x*(l-x) := by grind

theorem biased_scale (x p q a : Rat) (hp : p+q=1) (ha : p*a=q) :
    p*(a*a*x)+q*x=a*x := by grind

theorem hit_clock (x p q : Rat) (hp : p+q=1) :
    p*(x+1)+q*(x-1)=x-(q-p) := by grind

-- Two independent relative gaps share one random walker.
theorem gap_product (x y d : Rat) :
    d*((x-1)*y+(x+1)*y-2*x*y)+d*(x*(y-1)+x*(y+1)-2*x*y)+
    d*((x-1)*(y-1)+(x+1)*(y+1)-2*x*y)=2*d := by grind

-- Rational components of the singlet numerators, with both 1/sqrt(2)
-- factors stripped. Signed contraction is the scalar -1 on both entries.
def sing (a b : Bool) : Rat :=
  match a,b with
  | false,true => 1
  | true,false => -1
  | _,_ => 0

theorem transfer (a c : Bool) :
    sing a false * sing false c + sing a true * sing true c =
       if a=c then (-1:Rat) else 0 := by
  cases a <;> cases c <;> simp [sing] <;> grind

theorem symmetric_size (m : Rat) :
    2*(m+1) = (2*m+1)+1 := by grind

-- Sum of the squares of the spin block dimensions has the same parity
-- recursion as binomial(m+3,3), including the last spin-zero or spin-half term.
def blockSum : Nat → Rat
  | 0 => 1
  | 1 => 4
  | n+2 => blockSum n + ((n:Rat)+3)^2

theorem block_count (m : Nat) :
    6*blockSum m = ((m:Rat)+1)*((m:Rat)+2)*((m:Rat)+3) := by
  match m with
  | 0 => simp [blockSum]; grind
  | 1 => simp [blockSum]; grind
  | n+2 =>
    have h := block_count n
    rw [blockSum]
    simp only [Rat.natCast_add]
    grind

theorem record_bound (xs : List V) (r u : V → Rat) (m d : Rat)
    (h : ∀ i ∈ xs, 0 ≤ r i ∧ r i ≤ m+1 ∧ 0 ≤ u i)
    (size : total xs (fun i => r i*u i) = d) :
    total xs (fun i => (r i)^2*u i) ≤ (m+1)*d := by
  rw [← size,← total_mul]
  apply total_mono
  intro i hi
  have k := h i hi
  have := Rat.mul_le_mul_of_nonneg_right k.2.1 (Rat.mul_nonneg k.1 k.2.2)
  grind

-- Section 16. Exact budget implications before dividing by the rates.
theorem residual_spin (k : Rat) :
    (k+1/2)*(k+3/2)-3/4=k*(k+2) := by grind

theorem residual_nonneg (k : Rat) (h : k=0 ∨ 1 ≤ k) :
    3*k ≤ k*(k+2) := by
  rcases h with h|h
  · rw [h]
    simp
  · have := Rat.mul_nonneg (show 0 ≤ k by grind) (show 0 ≤ k-1 by grind)
    grind

theorem noisy_budget (k p q e hits left : Rat)
    (h0 : 0 ≤ left) (h1 : left+(q-p)*hits=k)
    (h2 : 3*left ≤ 2*e*p*hits) :
    (q-p)*hits ≤ k ∧ k ≤ (q-p+2*e*p/3)*hits := by grind

-- Section 19. A constructive induction proves the exact bound on
-- second moments for a spectrum with a cap on each eigenvalue.
theorem no_carry (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^2+b^2 ≤ (a+b)^2 := by
  have := Rat.mul_nonneg ha hb
  grind

theorem carry (d a b : Rat) (ha : a ≤ d) (hb : b ≤ d) :
    a^2+b^2 ≤ d^2+(a+b-d)^2 := by
  have := Rat.mul_nonneg (show 0 ≤ d-a by grind) (show 0 ≤ d-b by grind)
  grind

theorem spectrum (xs : List V) (f : V → Rat) (d : Rat)
    (hd : 0 < d) (bounds : ∀ i ∈ xs, 0 ≤ f i ∧ f i ≤ d) :
    ∃ (k : Nat) (t : Rat), 0 ≤ t ∧ t < d ∧
        total xs f = (k:Rat)*d+t ∧
        total xs (fun i => (f i)^2) ≤ (k:Rat)*d^2+t^2 := by
  induction xs with
  | nil =>
    refine ⟨0,0,by grind,hd,?_,?_⟩ <;> simp [total] <;> grind
  | cons i xs ih =>
    have h := bounds i (by simp)
    obtain ⟨k,t,a,b,c,e⟩ := ih (fun j hj => bounds j (by simp [hj]))
    by_cases u : f i+t < d
    · have n := no_carry (f i) t h.1 a
      refine ⟨k,f i+t,by grind,u,?_,?_⟩ <;> rw [total] <;> grind
    · have n := carry d (f i) t h.2 (by grind)
      refine ⟨k+1,f i+t-d,by grind,by grind,?_,?_⟩ <;>
        rw [total] <;> simp only [Rat.natCast_add] <;> grind

theorem short_row (k d t r : Rat) (h : r=k*d+t) :
    k*d^2+t^2=r*d-t*(d-t) := by grind

theorem square_nonneg (x : Rat) : 0 ≤ x^2 := by
  rw [show x^2 = x*x by grind]
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg h h
    grind

theorem overlap (xs : List V) (x y : V → Rat) (cap : Rat)
    (hx : total xs (fun i => (x i)^2) ≤ cap)
    (hy : total xs (fun i => (y i)^2) ≤ cap) :
    total xs (fun i => x i*y i) ≤ cap := by
  have h := total_mono xs (fun i => 2*(x i*y i))
    (fun i => (x i)^2+(y i)^2) (by
      intro i _
      have := square_nonneg (x i-y i)
      grind)
  rw [total_mul,total_add] at h
  grind

theorem residue_sum (xs : List V) (w r t : V → Rat) (d D : Rat)
    (h : total xs (fun i => w i*r i)=D) :
    total xs (fun i => w i*(r i*d-t i*(d-t i))) =
     d*D - total xs (fun i => w i*t i*(d-t i)) := by
  have e : ∀ i, w i*(r i*d-t i*(d-t i)) =
                   d*(w i*r i)-w i*t i*(d-t i) := by intro i; grind
  simp only [e,total_sub,total_mul,h]

-- Exact algebra after averaging the small-sector leakage of logical Paulis.
theorem leakage (d r a error : Rat) (hd : 0 ≤ d)
    (h : d*a ≤ r^2) (h' : r ≤ a+4*r*error^2) :
    r*(d-r) ≤ 4*r*d*error^2 := by
  have := Rat.mul_le_mul_of_nonneg_left h' hd
  grind


-- Occupied residues and the flag price. The row list enumerates spin
-- copies individually; s is the success contribution in gauge units.
theorem slot_balance (xs : List V) (r k t : V → Rat)
    (d g : Rat) (h : ∀ i, r i=d*k i+t i)
    (size : total xs r=d*g) :
    d*total xs k+total xs t=d*g := by
  have e : r = (fun i => d*k i+t i) := funext h
  rw [e,total_add,total_mul] at size
  exact size

theorem flagged_bound (xs : List V) (r k t s : V → Rat)
    (d g : Rat) (hd : 0 < d)
    (h : ∀ i, r i=d*k i+t i)
    (size : total xs r=d*g)
    (rank : ∀ i ∈ xs, s i ≤ k i) :
    d*total xs s + total xs t ≤ d*g := by
  have e := slot_balance xs r k t d g h size
  have a := total_mono xs s k rank
  have b := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ d by grind)
  grind

theorem flag_deficit (xs : List V) (r k t s : V → Rat)
    (d g : Rat) (hd : 0 < d)
    (h : ∀ i, r i=d*k i+t i)
    (size : total xs r=d*g)
    (rank : ∀ i ∈ xs, s i ≤ k i)
    (lost : 0 < total xs t) : total xs s < g := by
  have e := flagged_bound xs r k t s d g hd h size rank
  apply Classical.byContradiction
  intro u
  have a := Rat.mul_le_mul_of_nonneg_left (show g ≤ total xs s by grind)
             (show 0 ≤ d by grind)
  grind

-- Section 19A. A zero rotation trace balances the two fragment colors.
theorem parity_packing (even odd count : Rat)
    (rot : even-odd=0) (size : even+odd=count) :
    2*even=count ∧ 2*odd=count := by grind

theorem even_hot_score (n d full score : Rat)
    (size : 2*full+n=d)
    (value : d*score=2*full+n/2) :
    2*d*(1-score)=n := by grind

-- Classical product reduction used in the worst-occupant comparison.
theorem phase_weights (s d : Rat) (h : s^2 ≤ d) :
    s^2+(s^2-1) ≤ 2*d-1 := by grind

-- Word-tree depth drift and reciprocal geometric conductance.
theorem word_scale (b a y r : Rat) (h : b*a*r=y) :
    b*a*r^2+y=(b*a+y)*r := by grind

#print axioms total_constant
#print axioms total_add
#print axioms total_sub
#print axioms total_mul
#print axioms total_mono
#print axioms spin_sum
#print axioms retirement
#print axioms admission
#print axioms fair_scale
#print axioms fair_clock
#print axioms biased_scale
#print axioms hit_clock
#print axioms gap_product
#print axioms transfer
#print axioms symmetric_size
#print axioms block_count
#print axioms record_bound
#print axioms residual_spin
#print axioms residual_nonneg
#print axioms noisy_budget
#print axioms no_carry
#print axioms carry
#print axioms spectrum
#print axioms short_row
#print axioms square_nonneg
#print axioms overlap
#print axioms residue_sum
#print axioms leakage
#print axioms slot_balance
#print axioms flagged_bound
#print axioms flag_deficit
#print axioms parity_packing
#print axioms even_hot_score
#print axioms phase_weights
#print axioms word_scale
end Distinctions.C28
