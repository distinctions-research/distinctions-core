module

public import RenewalLaw

@[expose] public section

/-!
# How small can a driven sign reader be?

A call acts by the same involution on a resident state and one new bit.
The two input signs have positive weights a (+) and b (-), independently
of the current state. Count one unit for an incoming plus and subtract
one for an outgoing plus. This measures a parity imbalance, with no
conversion to physical energy.

For two connected resident states either every call switches the state,
so both input biases have the same stationary resident law, or charge
is an exact difference of a resident potential. The second possibility
gives zero charge on every closed run and zero mean in stationarity.
Three states suffice for both a nonzero mean charge and stationary
evidence of the input sign. The witness has no resets, extra records,
externally supplied clock phase or control depending on the bias.

All identities are cross-multiplied. Stationary weights need no common
normalization. The interpretation as probabilities assumes nonnegative
weights with positive sum.
-/
namespace ThreeReader
open Collision

variable {R : Type}

abbrev Gate (R : Type) := R × Bool → R × Bool
def reversible (g : Gate R) := ∀ x, g (g x) = x
def charge (g : Gate R) (x : R × Bool) : Int :=
  (x.2.toNat : Int) - (g x).2.toNat

def potential (g : Gate R) (h : R → Int) :=
  ∀ x, charge g x = h (g x).1 - h x.1

/-- The stream retains the final resident and sums actual exchanges. -/
def readRun (g : Gate R) (r : R) : List Bool → R × Int
  | [] => (r,0)
  | i::xs =>
      let tail := readRun g (g (r,i)).1 xs
      (tail.1,charge g (r,i) + tail.2)

theorem path_potential {g : Gate R} {h : R → Int} (w : potential g h)
    (r : R) (xs : List Bool) :
    (readRun g r xs).2 = h (readRun g r xs).1 - h r := by
  induction xs generalizing r with
  | nil => simp [readRun]
  | cons i xs ih =>
    simp only [readRun,ih,w (r,i)]
    omega

theorem charge_on_return {g : Gate R} {h : R → Int} (w : potential g h)
    (r : R) (xs : List Bool) (cycle : (readRun g r xs).1 = r) :
    (readRun g r xs).2 = 0 := by
  rw [path_potential w,cycle,Int.sub_self]

theorem undo_charge {g : Gate R} (rev : reversible g) (x : R × Bool) :
    charge g (g x) = -charge g x := by
  unfold charge
  rw [rev]
  omega

/-- A cross transition forces an outgoing cross at both residents. -/
def connected (g : Gate Bool) := ∃ x, (g x).1 ≠ x.1
def toggles (g : Gate Bool) := ∀ x, (g x).1 = !x.1

variable {g : Gate Bool}

theorem cross_at_each (rev : reversible g) (live : connected g) (r : Bool) :
    ∃ i, (g (r,i)).1 ≠ r := by
  obtain ⟨⟨a,i⟩,e⟩ := live
  change (g (a,i)).1 ≠ a at e
  by_cases h : a = r
  · subst r; exact ⟨i,e⟩
  have u : (g (a,i)).1 = r :=
    (Bool.eq_not_of_ne e).trans (Bool.eq_not_of_ne (Ne.symm h)).symm
  rw [← u]
  refine ⟨(g (a,i)).2,?_⟩
  change (g (g (a,i))).1 ≠ _
  rw [rev]
  exact Ne.symm e

/-- There is no room for a same-resident bit swap once that resident
has a cross transition. -/
theorem same_is_fixed (rev : reversible g) (live : connected g)
    (x : Bool × Bool) (stay : (g x).1 = x.1) : g x = x := by
  obtain ⟨r,i⟩ := x
  obtain ⟨j,cross⟩ := cross_at_each rev live r
  change (g (r,i)).1 = r at stay
  have ne : i ≠ j := by intro e; subst j; exact cross stay
  have other : (g (r,i)).2 ≠ j := by
    intro e
    have u : g (r,i) = (r,j) := Prod.ext stay e
    have v := rev (r,i)
    rw [u] at v
    exact cross (congrArg Prod.fst v)
  exact Prod.ext stay ((Bool.eq_not_of_ne other).trans (Bool.eq_not_of_ne ne).symm)

/-- One idle word leaves only one possible outgoing cross word from
that resident. Its inverse carries the opposite charge. -/
theorem idle_potential (rev : reversible g) (live : connected g)
    (r i : Bool) (idle : (g (r,i)).1 = r) : ∃ h, potential g h := by
  let price := charge g (r,!i)
  let h := fun t => if t = r then 0 else price
  have out (x : Bool × Bool) (start : x.1 = r) (cross : (g x).1 ≠ r) :
      charge g x = h (g x).1 - h x.1 := by
    obtain ⟨t,j⟩ := x
    change t = r at start
    subst t
    have e : j ≠ i := by intro eq; subst j; exact cross idle
    simp only [h,ite_eq_right cross,ite_true,Int.sub_zero]
    rw [Bool.eq_not_of_ne e]
  refine ⟨h,?_⟩
  intro x
  by_cases same : (g x).1 = x.1
  · simp [charge,same_is_fixed rev live x same]
  by_cases source : x.1 = r
  · exact out x source (by rw [← source]; exact same)
  have target : (g x).1 = r :=
    (Bool.eq_not_of_ne same).trans (Bool.eq_not_of_ne (Ne.symm source)).symm
  have u := out (g x) target (by rw [rev]; exact source)
  rw [undo_charge rev,rev] at u
  omega

theorem two_alternatives (rev : reversible g) (live : connected g) :
    toggles g ∨ ∃ h, potential g h := by
  by_cases idle : ∃ x, (g x).1 = x.1
  · obtain ⟨⟨r,i⟩,h⟩ := idle
    exact .inr (idle_potential rev live r i h)
  exact .inl (fun x => Bool.eq_not_of_ne (fun h => idle ⟨x,h⟩))

open Seed

/-- One call, with the two signs weighted independently of the state. -/
def sample (a b : Int) (w : R → Int) (value : R × Bool → Int) (r : R) :=
  w r * (a * value (r,true) + b * value (r,false))

def stationary (rs : List R) (g : Gate R) (a b : Int) (w : R → Int) :=
  ∀ h : R → Int,
    S rs (sample a b w (fun x => h (g x).1)) = (a+b) * S rs (fun r => w r * h r)

/-- Divide by (a+b) times the total resident weight for the mean. -/
def netCharge (rs : List R) (g : Gate R) (a b : Int) (w : R → Int) :=
  S rs (sample a b w (charge g))

theorem stationary_gradient {rs : List R} {gate : Gate R} {a b : Int} {w h : R → Int}
    (law : stationary rs gate a b w) (grad : potential gate h) :
    netCharge rs gate a b w = 0 := by
  have eq : sample a b w (charge gate) = fun r =>
      sample a b w (fun x => h (gate x).1) r - (a+b)*(w r*h r) := by
    funext r
    simp only [sample,grad (r,true),grad (r,false)]
    renewal_poly
  rw [netCharge,eq,sum_sub,sum_mul,law,Int.sub_self]

def binary := [false,true]

theorem toggle_uniform (switch : toggles g) (a b : Int) (w : Bool → Int)
    (pos : 0 < a+b) :
    stationary binary g a b w ↔ w false = w true := by
  constructor
  · intro h
    have e := h (fun t => if t then 1 else 0)
    simp [binary,S,sample,switch (false,true),switch (false,false),
      switch (true,true),switch (true,false)] at e
    exact Int.eq_of_mul_eq_mul_right (by omega : a+b ≠ 0)
      (by rw [Int.mul_comm (w true)]; exact e)
  · intro h test
    simp [binary,S,sample,switch (false,true),switch (false,false),
      switch (true,true),switch (true,false),h]
    renewal_poly

/-- Either no stationary resident test detects the sign of the input
bias or charge vanishes in stationarity and on every closed path.
Both options may hold. -/
theorem binary_obstruction (rev : reversible g) (live : connected g) :
    (toggles g ∧ ∀ a b w, 0 < a+b →
      (stationary binary g a b w ↔ w false = w true)) ∨
    ((∃ h, potential g h) ∧
      (∀ a b w, stationary binary g a b w → netCharge binary g a b w = 0) ∧
      ∀ r xs, (readRun g r xs).1 = r → (readRun g r xs).2 = 0) := by
  rcases two_alternatives rev live with sw|⟨h,d⟩
  · exact .inl ⟨sw,toggle_uniform sw⟩
  · exact .inr ⟨⟨h,d⟩,fun _ _ _ law => stationary_gradient law d,charge_on_return d⟩

inductive Site where
  | zero | one | two
  deriving DecidableEq

open Site
def trio := [zero,one,two]

/-- The three undirected pairings are 0+ with 1-, 1+ with 2+,
and 2- with 0-. -/
def triangle : Gate Site
  | (zero,true) => (one,false)
  | (one,false) => (zero,true)
  | (one,true) => (two,true)
  | (two,true) => (one,true)
  | (two,false) => (zero,false)
  | (zero,false) => (two,false)

theorem triangle_reversible : reversible triangle := by
  rintro ⟨i,j⟩
  cases i <;> cases j <;> rfl

theorem triangle_connected (i j : Site) (ne : i ≠ j) :
    ∃ input, (triangle (i,input)).1 = j := by
  cases i <;> cases j <;> first | contradiction | decide

theorem triangle_cycles :
    readRun triangle zero [true,true,false] = (zero,1) ∧
    readRun triangle zero [false,true,false] = (zero,-1) := by decide

def weights (a b : Int) : Site → Int
  | zero => b*(2*a+b)
  | one => a*(a+2*b)
  | two => (a+b)*(a+b)-a*b

def Z (a b : Int) := S trio (weights a b)

theorem triangle_total (a b : Int) : Z a b = (a+2*b)*(2*a+b) := by
  simp [Z,S,trio,weights]
  renewal_poly

theorem triangle_swap (a b : Int) :
    weights b a zero = weights a b one ∧ weights b a one = weights a b zero ∧
    weights b a two = weights a b two ∧ Z b a = Z a b := by
  simp only [weights,triangle_total]
  refine ⟨?_,?_,?_,?_⟩ <;> renewal_poly

theorem triangle_stationary (a b : Int) :
    stationary trio triangle a b (weights a b) := by
  intro h
  simp [S,trio,sample,triangle,weights]
  renewal_poly

theorem triangle_current (a b : Int) :
    netCharge trio triangle a b (weights a b) = a*b*(a-b) := by
  simp [netCharge,S,trio,sample,triangle,weights,charge]
  renewal_poly

theorem triangle_positive {a b : Int} (p : 0 < a) (q : 0 < b) :
    0 < Z a b ∧ ∀ i, 0 < weights a b i := by
  rw [triangle_total]
  refine ⟨Int.mul_pos (by omega) (by omega),?_⟩
  intro i
  cases i with
  | zero => exact Int.mul_pos q (by omega)
  | one => exact Int.mul_pos p (by omega)
  | two =>
    have e : weights a b two = a*a+a*b+b*b := by unfold weights; renewal_poly
    rw [e]
    have := Int.mul_pos p p
    have := Int.mul_pos p q
    have := Int.mul_pos q q
    omega

/-- Every stationary solution is proportional to the displayed one.
Testing sites 0 and 1 suffices to determine both masses. -/
theorem triangle_unique {a b : Int} {w : Site → Int} (law : stationary trio triangle a b w)
    (i : Site) : w i * Z a b = S trio w * weights a b i := by
  have low := law (fun t => if t = zero then 1 else 0)
  have high := law (fun t => if t = one then 1 else 0)
  simp [trio,S,sample,triangle] at low high
  simp only [Int.mul_add,Int.add_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at low high
  have x : w zero * (a+2*b) = S trio w * b := by
    simp [S,trio]
    renewal_poly
  have y : w one * (2*a+b) = S trio w * a := by
    simp [S,trio]
    renewal_poly
  have e : w zero * Z a b = S trio w * weights a b zero := by
    rw [triangle_total,← Int.mul_assoc,x,Int.mul_assoc,weights]
  have f : w one * Z a b = S trio w * weights a b one := by
    rw [triangle_total,Int.mul_comm (a+2*b),← Int.mul_assoc,y,Int.mul_assoc,weights]
  cases i with
  | zero => exact e
  | one => exact f
  | two =>
    have all : S trio w * Z a b = S trio w *
        (weights a b zero + (weights a b one + weights a b two)) := by simp [Z,S,trio]
    have total : S trio w = w zero + (w one + w two) := by simp [S,trio]
    rw [Int.mul_add,Int.mul_add,← e,← f] at all
    conv at all => lhs; rw [total,Int.add_mul,Int.add_mul]
    omega

/-- The only bond with nonzero charge is the 0+ ↔ 1- pair. Its
net traffic equals the circulation on both other bonds. -/
theorem triangle_circulation (a b : Int) :
    let w := weights a b
    let j := netCharge trio triangle a b w
    w zero*a - w one*b = j ∧ w one*a - w two*a = j ∧ w two*b - w zero*b = j := by
  simp only [triangle_current,weights]
  refine ⟨?_,?_,?_⟩ <;> renewal_poly

def observed (w : Site → Int) (test : Site → Bool) :=
  S trio (fun i => if test i then w i else 0)

/-- The optimal binary resident test is simply "is this site 1?".
The largest absolute difference divided by the common normalizer Z
is total variation. -/
theorem triangle_tv (a b : Int) :
    let gap := fun h => observed (weights a b) h - observed (weights b a) h
    gap (fun i => decide (i = one)) = a*a-b*b ∧
      ∀ h, (gap h).natAbs ≤ (a*a-b*b).natAbs := by
  have e : weights a b one - weights b a one = a*a-b*b := by
    simp only [weights]; renewal_poly
  have x : weights a b zero - weights b a zero = -(a*a-b*b) := by
    simp only [weights]; renewal_poly
  obtain ⟨_,_,z,_⟩ := triangle_swap a b
  constructor
  · simpa [observed,trio,S] using e
  · intro h
    have u : observed (weights a b) h - observed (weights b a) h =
        (if h one then a*a-b*b else 0) - (if h zero then a*a-b*b else 0) := by
      simp only [observed,trio,S,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
      cases h zero <;> cases h one <;> simp <;> omega
    dsimp only
    rw [u]
    cases h zero <;> cases h one <;> simp

/-- A strictly biased input yields both current and a resident test
of that input. Negative bias follows by swapping the two weights. -/
theorem three_suffice {a b : Int} (q : 0 < b) (bias : b < a) :
    reversible triangle ∧ stationary trio triangle a b (weights a b) ∧
    stationary trio triangle b a (weights b a) ∧
    0 < netCharge trio triangle a b (weights a b) ∧
    observed (weights b a) (fun i => decide (i = one)) <
      observed (weights a b) (fun i => decide (i = one)) := by
  refine ⟨triangle_reversible,triangle_stationary _ _,triangle_stationary _ _,?_,?_⟩
  · rw [triangle_current]
    exact Int.mul_pos (Int.mul_pos (by omega) q) (by omega)
  · have d := (triangle_tv a b).1
    dsimp only at d
    have e : a*a-b*b = (a+b)*(a-b) := by renewal_poly
    have pos := Int.mul_pos (by omega : 0 < a+b) (by omega : 0 < a-b)
    omega

/-- After normalization, the mean charge is p(1-p) times the signed
variation gap of the optimal test, with p=a/(a+b). -/
theorem evidence_current (a b : Int) :
    (a+b) * netCharge trio triangle a b (weights a b) =
      a*b*(observed (weights a b) (fun i => decide (i = one)) -
           observed (weights b a) (fun i => decide (i = one))) := by
  have e := (triangle_tv a b).1
  dsimp only at e
  rw [triangle_current,e]
  renewal_poly

/-- Strictly positive input weights keep the stationary variation
distance of this gate below one half, even for strongly biased inputs. -/
theorem triangle_tv_ceiling {a b : Int} (p : 0 < a) (q : 0 < b) :
    2 * ((a*a-b*b).natAbs : Int) < Z a b := by
  have left : Z a b - 2*(a*a-b*b) = 5*(a*b)+4*(b*b) := by
    rw [triangle_total]
    renewal_poly
  have right : Z a b + 2*(a*a-b*b) = 5*(a*b)+4*(a*a) := by
    rw [triangle_total]
    renewal_poly
  have := Int.mul_pos p p
  have := Int.mul_pos p q
  have := Int.mul_pos q q
  omega

/-- A single resident state gives identical normalized resident tests,
independently of the gate and the input weights. -/
theorem singleton_obstruction (gate : Gate Unit) (w v : Unit → Int) (a b : Int) :
    stationary [()] gate a b w ∧ stationary [()] gate b a v ∧
    ∀ h : Unit → Int, S [()] v * S [()] (fun r => w r * h r) =
      S [()] w * S [()] (fun r => v r * h r) := by
  have same (x : Unit) : x = () := by cases x; rfl
  refine ⟨?_,?_,?_⟩
  · intro test
    simp [S,sample,same (gate ((),true)).1,same (gate ((),false)).1]
    renewal_poly
  · intro test
    simp [S,sample,same (gate ((),true)).1,same (gate ((),false)).1]
    renewal_poly
  · intro test
    simp [S]
    ac_rfl

end ThreeReader
