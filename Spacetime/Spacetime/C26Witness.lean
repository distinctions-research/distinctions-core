module

public import Std

@[expose] public section

namespace Distinctions.C26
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


variable {W I J : Type}

theorem exchange (xs : List V) (ys : List W) (f : V → W → Rat) :
    total xs (fun i => total ys (f i)) =
      total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    simp only [total]
    rw [total_constant]
    grind
  | cons x xs ih =>
    simp only [total]
    rw [total_add,ih]

-- Real finite sums after changing the metric on the intermediate
-- space. xs enumerate coordinates, ks and ls enumerate Kraus rows.
def mass (xs : List V) (ks : List I) (x : I → V → Rat) :=
  total ks (fun k => total xs (fun v => (x k v)^2))

def paired (xs : List V) (ks : List I) (ls : List J)
    (x : I → V → Rat) (y : J → V → Rat) :=
  total ls (fun l => total ks (fun k => (total xs (fun v => x k v * y l v))^2))

theorem paired_bound (xs : List V) (ks : List I) (ls : List J)
    (x : I → V → Rat) (y : J → V → Rat) :
    paired xs ks ls x y ≤ mass xs ks x * mass xs ls y := by
  unfold paired
  rw [show mass xs ks x * mass xs ls y =
      total ls (fun l => mass xs ks x * total xs (fun v => (y l v)^2)) by
    rw [total_mul]; rfl]
  apply total_mono
  intro l _
  rw [Rat.mul_comm]
  unfold mass
  rw [← total_mul]
  apply total_mono
  intro k _
  rw [Rat.mul_comm (total xs (fun v => y l v ^ 2))]
  exact cauchy xs (x k) (y l)

-- Section 10. score i is the normalized ratio a_i*f_i/(sum_j a_j*p_ij).
-- The hypothesis on the paired sum clears its positive denominator.
theorem memory_price (rows : List W) (xs : List V) (ks : List I) (ls : List J)
    (x : W → I → V → Rat) (y : W → J → V → Rat) (score : W → Rat)
    (d m : Rat)
    (pos : ∀ i ∈ rows, 0 < mass xs ks (x i))
    (norm : ∀ i ∈ rows, (d*score i) * mass xs ks (x i) = paired xs ks ls (x i) (y i))
    (capacity : total rows (fun i => mass xs ls (y i)) ≤ m) :
    d * total rows score ≤ m := by
  rw [← total_mul]
  have h := total_mono rows (fun i => d*score i) (fun i => mass xs ls (y i)) (by
    intro i hi
    have p := pos i hi
    have n := norm i hi
    have u := paired_bound xs ks ls (x i) (y i)
    apply Classical.byContradiction
    intro a
    have := Rat.mul_pos p (show 0 < d*score i-mass xs ls (y i) by grind)
    grind)
  grind

theorem repeated_price (rows : List W) (d m lower : Rat) (score : W → Rat)
    (hd : 0 ≤ d) (h : ∀ i ∈ rows, lower ≤ score i)
    (capacity : d*total rows score ≤ m) :
    d*(rows.length : Rat)*lower ≤ m := by
  have k := total_mono rows (fun _ => lower) score h
  rw [total_constant] at k
  have := Rat.mul_le_mul_of_nonneg_left k hd
  grind

-- Section 09. The diagonal difference from its mean is the excess
-- squared norm over the squared trace divided by the input dimension.
theorem variance (xs : List V) (f : V → Rat) (m : Rat)
    (h : total xs f=(xs.length : Rat)*m) :
    total xs (fun i => (f i-m)^2) =
      total xs (fun i => (f i)^2) - (xs.length : Rat)*m^2 := by
  have e : ∀ i, (f i-m)^2 = (f i)^2 + m^2 - (2*m)*f i := by
    intro i
    grind
  simp only [e,total_sub,total_add,total_constant,total_mul,h]
  grind

-- A finite form of the noncommutative audit. Vectors represent effects
-- in a fixed linear coordinate system and a kernel propagates them backwards.
abbrev Vec (I : Type) := I → Rat
abbrev Kernel (I : Type) := I → I → Rat
def applyK (xs : List I) (T : Kernel I) (f : Vec I) : Vec I :=
   fun i => total xs (fun j => T i j*f j)

def powers (xs : List I) (T : Kernel I) (f : Vec I) : Nat → Vec I
  | 0 => f
  | n+1 => applyK xs T (powers xs T f n)

theorem apply_add (xs : List I) (T : Kernel I) (f g : Vec I) :
    applyK xs T (fun i => f i+g i) =
     (fun i => applyK xs T f i + applyK xs T g i) := by
  funext i
  have h : ∀ j, T i j*(f j+g j) = T i j*f j + T i j*g j := by intro j; grind
  simp only [applyK,h,total_add]

theorem kernel_add (xs : List I) (T U : Kernel I) (f : Vec I) :
    applyK xs (fun i j => T i j+U i j) f =
     (fun i => applyK xs T f i + applyK xs U f i) := by
  funext i
  have h : ∀ j, (T i j+U i j)*f j = T i j*f j + U i j*f j := by intro j; grind
  simp only [applyK,h,total_add]


theorem iterate_add (xs : List I) (T : Kernel I) (f g : Vec I) (n : Nat) :
    powers xs T (fun i => f i+g i) n =
     (fun i => powers xs T f n i + powers xs T g n i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powers,ih,apply_add]; rfl

theorem slide (xs : List I) (T : Kernel I) (f : Vec I) (n : Nat) :
    powers xs T (applyK xs T f) n = powers xs T f (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powers,ih]; rfl

theorem fixed (xs : List I) (T : Kernel I) (f : Vec I) (n : Nat)
    (h : applyK xs T f=f) : powers xs T f n=f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powers,ih,h]

def terms (xs : List I) (T : Kernel I) (f : Vec I) : Nat → Vec I
  | 0 => fun _ => 0
  | n+1 => fun i => terms xs T f n i + powers xs T f n i

-- H = S* H. The remainder is P*^n H. Every earlier term corresponds
-- to the first failure followed by indefinite operation.
theorem first_failure (xs : List I) (P B : Kernel I) (H : Vec I)
    (h : applyK xs (fun i j => P i j + B i j) H = H) (n : Nat) (i : I) :
    H i = terms xs P (applyK xs B H) n i + powers xs P H n i := by
  rw [kernel_add] at h
  induction n with
  | zero => simp [terms,powers]; grind
  | succ n ih =>
    have k := congrFun (congrArg (fun v => powers xs P v n) h) i
    change powers xs P (fun j => applyK xs P H j + applyK xs B H j) n i =
        powers xs P H n i at k
    rw [iterate_add,slide] at k
    rw [terms]
    grind

-- J = P* J. The sum is over the position of the last failure.
theorem last_failure (xs : List I) (P B : Kernel I) (F : Vec I)
    (h : applyK xs P F = F) (n : Nat) (i : I) :
    let S := fun i j => P i j + B i j
    powers xs S F n i = F i + terms xs S (applyK xs B F) n i := by
  let S := fun i j => P i j + B i j
  change powers xs S F n i = F i + terms xs S (applyK xs B F) n i
  have hk : applyK xs S F = (fun j => F j + applyK xs B F j) := by
    unfold S
    rw [kernel_add,h]
  induction n with
  | zero => simp [terms,powers]; grind
  | succ n ih =>
    rw [← slide,hk,iterate_add,terms]
    grind

-- Formal scalar steps in section 14. m is the unshifted moment
-- generating series evaluated at x wherever the denominators exist.
theorem moment_equation (m x b c : Rat)
    (h : (m-1)*(1-b*x*m)=c*x*m) :
    m = 1+(c-b)*x*m+b*x*m^2 := by grind

theorem reparametrize (a v : Rat) :
    a*v - (1-a)*(1-v) = a+v-1 := by grind

-- Positive pivots of the two parity blocks force positive determinants.
def gramDet (b c : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => gramDet b c n * (b*c)^n

theorem rat_pow_pos (c : Rat) (hc : 0 < c) (n : Nat) : 0 < c^n := by
  induction n with
  | zero => simp; grind
  | succ n ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih hc

theorem moment_nonzero (b c : Rat) (hb : 0 < b) (hc : 0 < c) (n : Nat) :
    0 < gramDet b c n := by
  induction n with
  | zero => simp [gramDet]; grind
  | succ n ih =>
    rw [gramDet]
    exact Rat.mul_pos ih (rat_pow_pos _ (Rat.mul_pos hb hc) n)

theorem parity_det_pos (u b c : Rat) (hu : 0 < u) (hb : 0 < b) (hc : 0 < c)
    (n : Nat) :
    0 < u^(2*n) * gramDet b c n * (c^n * gramDet b c n) := by
  have h := moment_nonzero b c hb hc n
  exact Rat.mul_pos (Rat.mul_pos (rat_pow_pos u hu _) h)
    (Rat.mul_pos (rat_pow_pos c hc n) h)


#print axioms total_constant
#print axioms total_add
#print axioms total_sub
#print axioms total_mul
#print axioms total_mono
#print axioms square_nonneg
#print axioms cross_square
#print axioms cauchy
#print axioms exchange
#print axioms paired_bound
#print axioms memory_price
#print axioms repeated_price
#print axioms variance
#print axioms apply_add
#print axioms kernel_add
#print axioms iterate_add
#print axioms slide
#print axioms fixed
#print axioms first_failure
#print axioms last_failure
#print axioms moment_equation
#print axioms reparametrize
#print axioms rat_pow_pos
#print axioms moment_nonzero
#print axioms parity_det_pos
end Distinctions.C26
