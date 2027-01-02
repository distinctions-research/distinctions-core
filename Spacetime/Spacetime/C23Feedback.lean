module

public import Std

@[expose] public section

namespace Distinctions.C23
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

theorem square_nonneg (x : Rat) : 0 ≤ x^2 := by
  rw [show x^2 = x*x by grind]
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg h h
    grind


-- A finite stopped transport path. r,l move the common position.
-- u,d move only the separation.
inductive Step
| r | l | u | d
deriving DecidableEq
open Step

def center : Step → Int
  | r => 1
  | l => -1
  | u | d => 0

def gap : Step → Int
  | u => 1
  | d => -1
  | r | l => 0

def flip : Step → Step
  | r => l
  | l => r
  | u => u
  | d => d

def weight (p q : Rat) : Step → Rat
  | r => p^2
  | l => q^2
  | u | d => p*q

def endpoint : List Step → Int
  | [] => 0
  | s::ss => center s + endpoint ss

def prob (p q : Rat) : List Step → Rat
  | [] => 1
  | s::ss => weight p q s * prob p q ss

theorem normalized (p q : Rat) (h : p+q=1) :
    total [r,l,u,d] (weight p q) = 1 := by
  simp only [total,weight]
  rw [show p^2+(q^2+(p*q+(p*q+0)))=(p+q)^2 by grind,h]
  grind

theorem gap_unchanged (s : Step) : gap (flip s) = gap s := by
  cases s <;> rfl

theorem gap_path (ss : List Step) :
    (ss.map flip).map gap = ss.map gap := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [List.map_cons,List.map_cons,List.map_cons,gap_unchanged,ih]

theorem mirrored_position (ss : List Step) :
    endpoint (ss.map flip) = -endpoint ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons,endpoint,endpoint,ih]
    cases s <;> simp only [center,flip] <;> omega

theorem mirrored_probability (p q : Rat) (ss : List Step) :
    prob p q (ss.map flip) = prob q p ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons,prob,prob,ih]
    cases s <;> simp only [flip,weight] <;> grind

theorem local_ratio (t q : Rat) (ht : t ≠ 0) (s : Step) :
    weight (t*q) q s = weight q (t*q) s * (t^2 : Rat)^(center s) := by
  have h : (t^2 : Rat) ≠ 0 := by
    rw [show t^2=t*t by grind]
    exact fun e => (Rat.mul_eq_zero.mp e).elim ht ht
  cases s with
  | r => simp only [center,weight,Rat.zpow_one]; grind
  | l =>
    simp only [center,weight,Rat.zpow_neg,Rat.zpow_one]
    rw [show (t*q)^2 = q^2*t^2 by grind,Rat.mul_assoc,Rat.mul_inv_cancel _ h,Rat.mul_one]
  | u | d => simp only [center,weight,Rat.zpow_zero]; grind

theorem likelihood (t q : Rat) (ht : t ≠ 0) (ss : List Step) :
    prob (t*q) q ss = prob q (t*q) ss * (t^2 : Rat)^(endpoint ss) := by
  have h : (t^2 : Rat) ≠ 0 := by
    rw [show t^2=t*t by grind]
    exact fun e => (Rat.mul_eq_zero.mp e).elim ht ht
  induction ss with
  | nil => simp [prob,endpoint]
  | cons s ss ih =>
    rw [prob,prob,endpoint,Rat.zpow_add h,local_ratio t q ht s,ih]
    grind

theorem local_affinity_square (p q : Rat) (s : Step) :
    weight p q s * weight q p s = (p*q)^2 := by
  cases s <;> simp only [weight] <;> grind

theorem path_affinity_square (p q : Rat) (ss : List Step) :
    prob p q ss * prob q p ss = ((p*q)^ss.length)^2 := by
  induction ss with
  | nil => simp [prob]; grind
  | cons s ss ih =>
    rw [prob,prob,List.length_cons,Rat.pow_succ (p*q)]
    have e := local_affinity_square p q s
    rw [show weight p q s * prob p q ss * (weight q p s * prob q p ss) =
          (weight p q s * weight q p s)*(prob p q ss * prob q p ss) by grind,
        e,ih]
    grind

-- This finite calculation uses rational amplitudes.
-- In this part a and b denote amplitudes, not probabilities.
theorem cross_square (is : List V) (x y : V → Rat) (a b : Rat) :
    2*a*b*total is (fun i => x i*y i) ≤
    a^2*total is (fun i => (y i)^2) + b^2*total is (fun i => (x i)^2) := by
  have h := total_mono is (fun i => 2*a*b*(x i*y i))
    (fun i => a^2*(y i)^2 + b^2*(x i)^2) (by
      intro i _
      have e := square_nonneg (a*y i-b*x i)
      grind)
  rw [total_mul,total_add,total_mul,total_mul] at h
  exact h

theorem cauchy (is : List V) (x y : V → Rat) :
    (total is (fun i => x i*y i))^2 ≤
      total is (fun i => (x i)^2) * total is (fun i => (y i)^2) := by
  induction is with
  | nil => simp only [total]; grind
  | cons i is ih =>
    have h := cross_square is x y (x i) (y i)
    simp only [total]
    grind

def lo (a b : Rat) := if a ≤ b then a else b
def hi (a b : Rat) := if a ≤ b then b else a

theorem split_product (a b : Rat) : lo a b * hi a b = a*b := by
  unfold lo hi
  split <;> grind

theorem split_sum (a b : Rat) :
    (hi a b)^2 = a^2 + b^2 - (lo a b)^2 := by
  unfold lo hi
  split <;> grind

def affinity (is : List V) (a b : V → Rat) :=
  total is (fun i => a i*b i)

def exactMass (is : List V) (a b : V → Rat) :=
  total is (fun i => (lo (a i) (b i))^2)

theorem destination_lower (is : List V) (a b : V → Rat)
    (ha : total is (fun i => (a i)^2) = 1)
    (hb : total is (fun i => (b i)^2) = 1) :
    (affinity is a b)^2 ≤ exactMass is a b * (2-exactMass is a b) := by
  have h := cauchy is (fun i => lo (a i) (b i)) (fun i => hi (a i) (b i))
  simp only [split_product,split_sum] at h
  rw [total_sub,total_add,ha,hb,show (1:Rat)+1=2 by grind] at h
  exact h

theorem lo_product (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (lo a b)^2 ≤ a*b := by
  unfold lo
  split
  · next h =>
    have := Rat.mul_le_mul_of_nonneg_left h ha
    grind
  · next h =>
    have := Rat.mul_le_mul_of_nonneg_right (show b ≤ a by grind) hb
    grind

theorem destination_upper (is : List V) (a b : V → Rat)
    (ha : ∀ i ∈ is, 0 ≤ a i) (hb : ∀ i ∈ is, 0 ≤ b i) :
    exactMass is a b ≤ affinity is a b := by
  exact total_mono is _ _ (fun i hi => lo_product _ _ (ha i hi) (hb i hi))

theorem accept_bound (is : List V) (p q accept : V → Rat)
    (hp : ∀ i ∈ is, accept i ≤ p i) (hq : ∀ i ∈ is, accept i ≤ q i) :
    total is accept ≤ total is (fun i => lo (p i) (q i)) := by
  apply total_mono
  intro i hi
  unfold lo
  split
  · exact hp i hi
  · exact hq i hi

variable {W : Type}

theorem affinity_pair (xs : List V) (ys : List W) (a b : V → Rat)
    (c d : W → Rat) :
    total xs (fun i => total ys (fun j => (a i*c j)*(b i*d j))) =
    affinity xs a b * affinity ys c d := by
  have e : ∀ i j, (a i*c j)*(b i*d j)=(a i*b i)*(c j*d j) := by
    intro i j
    grind
  simp only [e,total_mul]
  unfold affinity
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total]; grind

-- If both jobs have to pass immediately, their pointwise accepted
-- mass cannot exceed the single final test on the same old label.
theorem positive_lo (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ lo a b := by unfold lo; split <;> assumption

theorem min_mul_bound (a b c d : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    lo a b * lo c d ≤ lo (a*c) (b*d) := by
  have hl := positive_lo a b ha hb
  have lr := positive_lo c d hc hd
  have A : lo a b ≤ a := by unfold lo; split <;> grind
  have B : lo a b ≤ b := by unfold lo; split <;> grind
  have C : lo c d ≤ c := by unfold lo; split <;> grind
  have D : lo c d ≤ d := by unfold lo; split <;> grind
  have e1 := Rat.mul_le_mul_of_nonneg_right A lr
  have e2 := Rat.mul_le_mul_of_nonneg_left C ha
  have e3 := Rat.mul_le_mul_of_nonneg_right B lr
  have e4 := Rat.mul_le_mul_of_nonneg_left D hb
  change _ ≤ (if a*c ≤ b*d then a*c else b*d)
  split <;> grind

theorem immediate_bound (xs : List V) (ys : List W)
    (p q : V → Rat) (r s : W → Rat)
    (hp : ∀ i ∈ xs, 0 ≤ p i) (hq : ∀ i ∈ xs, 0 ≤ q i)
    (hr : ∀ j ∈ ys, 0 ≤ r j) (hs : ∀ j ∈ ys, 0 ≤ s j) :
    total xs (fun i => lo (p i) (q i)) * total ys (fun j => lo (r j) (s j)) ≤
    total xs (fun i => total ys (fun j => lo (p i*r j) (q i*s j))) := by
  rw [Rat.mul_comm, ← total_mul]
  apply total_mono
  intro i hi
  rw [Rat.mul_comm, ← total_mul]
  apply total_mono
  intro j hj
  exact min_mul_bound _ _ _ _ (hp i hi) (hq i hi) (hr j hj) (hs j hj)

-- Two indistinguishable individual observers can still jointly learn.
-- These masses refer to the duration orders 1,2 and 2,1 with final sign ±.
def record (p q : Rat) (order plus : Bool) :=
  (2*p^2*q^2) * (if order = plus then p^2 else q^2)

theorem timing_blind (p q : Rat) (order : Bool) :
    record p q order false + record p q order true =
    record q p order false + record q p order true := by
  cases order <;> simp [record] <;> grind

theorem displacement_blind (p q : Rat) (plus : Bool) :
    record p q false plus + record p q true plus =
    record q p false plus + record q p true plus := by
  cases plus <;> simp [record] <;> grind

theorem jointly_visible (p q : Rat) (h : p+q=1) :
    record p q true true - record q p true true = 2*p^2*q^2*(p-q) := by
  simp only [record,ite_true]
  have k : p^2-q^2 = p-q := by
    rw [show p^2-q^2 = (p-q)*(p+q) by grind,h]
    grind
  rw [← k]
  grind


-- The accepted fraction times its excess Bell score is constrained
-- by the affinity of the entire persistent record, including rejects.
theorem accepted_score (is : List V) (a b A B : V → Rat) (f s : Rat)
    (ha : ∀ i ∈ is, 0 ≤ a i ∧ a i ≤ A i)
    (hb : ∀ i ∈ is, 0 ≤ b i ∧ b i ≤ B i)
    (hs : total is (fun i => (a i)^2) = s)
    (ht : total is (fun i => (b i)^2) = s)
    (hf : 4*s*f ≤ total is (fun i => (a i+b i)^2)) :
    (2*f-1)*s ≤ affinity is A B := by
  have c : affinity is a b ≤ affinity is A B := by
    apply total_mono
    intro i hi
    obtain ⟨p,q⟩ := ha i hi
    obtain ⟨r,t⟩ := hb i hi
    have u := Rat.mul_le_mul_of_nonneg_right q r
    have v := Rat.mul_le_mul_of_nonneg_left t (show 0 ≤ A i by grind)
    grind
  have e : (fun i => (a i+b i)^2) =
      (fun i => (a i)^2 + (b i)^2 + 2*(a i*b i)) := by
    funext i
    grind
  rw [e,total_add,total_add,hs,ht,total_mul] at hf
  unfold affinity at *
  grind

-- At maximal exact mass the two failure laws have disjoint support.
theorem disjoint_failure (p q : Rat) : (p-lo p q)*(q-lo p q)=0 := by
  unfold lo
  split <;> grind

#print axioms total_constant
#print axioms total_add
#print axioms total_sub
#print axioms total_mul
#print axioms total_mono
#print axioms square_nonneg
#print axioms normalized
#print axioms gap_unchanged
#print axioms gap_path
#print axioms mirrored_position
#print axioms mirrored_probability
#print axioms local_ratio
#print axioms likelihood
#print axioms local_affinity_square
#print axioms path_affinity_square
#print axioms cross_square
#print axioms cauchy
#print axioms split_product
#print axioms split_sum
#print axioms destination_lower
#print axioms lo_product
#print axioms destination_upper
#print axioms accept_bound
#print axioms affinity_pair
#print axioms positive_lo
#print axioms min_mul_bound
#print axioms immediate_bound
#print axioms timing_blind
#print axioms displacement_blind
#print axioms jointly_visible
#print axioms accepted_score
#print axioms disjoint_failure
end Distinctions.C23
