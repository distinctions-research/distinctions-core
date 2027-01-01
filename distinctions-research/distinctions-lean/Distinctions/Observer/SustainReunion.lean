module

public import Std

@[expose] public section

/-!
Complete local tables for the returning pair. Lean 4.19.0 and Std.

Words encode the two coefficients of 1 and alpha, least bit first.
The contact writes its two output marks in left and right port order.
A true reflection leaves each payload on its own side. The physical wire
calculation below follows the Pauli labels modulo their overall phase.

No probability space or infinite lattice is assumed. All finite counts
are cardinalities over equiprobable exterior pairs. The last recurrences
apply when the next pair of exterior inputs is again uniform conditional
on the entire surviving run. Freshness, the quantum realization of Pauli
labels, and occurrence of these histories in a gas are separate arguments.
-/

namespace Distinctions.Observer.Reunion

abbrev Mark := Fin 4
abbrev Pair := Mark × Mark

def add (x y : Mark) : Mark := Fin.ofNat' 4 (Nat.xor x.val y.val)
local infixl:65 " ⊞ " => add

def alpha (x : Mark) : Mark :=
  if x = 0 then 0 else if x = 1 then 2 else if x = 2 then 3 else 1

def delta (a b : Mark) : Mark := a ⊞ b
def F (a b : Mark) : Pair :=
  let change := alpha (delta a b)
  (a ⊞ change, b ⊞ change)

def reflect (a b : Mark) : Bool :=
  decide (delta a b = 1 ∨ (a = b ∧ a.val < 2))

theorem add_cancel : ∀ x y : Mark, x ⊞ y ⊞ y = x := by decide
theorem alpha_cycle : ∀ d : Mark, alpha (alpha (alpha d)) = d := by decide
theorem mixer : ∀ a b : Mark,
    delta (F a b).1 (F a b).2 = delta a b ∧
    F (F a b).1 (F a b).2 = (a,b) ∧
    reflect (F a b).1 (F a b).2 = reflect a b := by decide
theorem symmetric : ∀ a b : Mark, F b a = (F a b).swap ∧
    reflect a b = reflect b a := by decide

/-- Express a scalar multiplication by a single binary coordinate. -/
def bit (x : Bool) (d : Mark) : Mark := if x then d else 0
def chart (d : Mark) (i j : Bool) : Pair :=
  (bit i d ⊞ bit j (alpha d), bit (!i) d ⊞ bit j (alpha d))

theorem role_exists_unique : ∀ a b : Mark, delta a b ≠ 0 →
    ∃ i j : Bool, chart (delta a b) i j = (a,b) ∧
      ∀ s t : Bool, chart (delta a b) s t = (a,b) → s = i ∧ t = j := by
  decide

theorem chart_delta : ∀ (d : Mark) (i j : Bool),
    delta (chart d i j).1 (chart d i j).2 = d := by decide
theorem chart_swap : ∀ (d : Mark) (i j : Bool),
    (chart d i j).swap = chart d (!i) j := by decide
theorem chart_update : ∀ (d : Mark) (i j : Bool),
    F (chart d i j).1 (chart d i j).2 = chart d i (!j) := by decide

/-- The two exterior inputs at the side contacts are x and y.
    The interior outputs point back to the center. -/
def leftD (a b x : Mark) : Mark := delta x (F a b).1
def rightD (a b y : Mark) : Mark := delta (F a b).2 y
def leftOut (a b x : Mark) : Mark := (F x (F a b).1).2
def rightOut (a b y : Mark) : Mark := (F (F a b).2 y).1
def meet (a b x y : Mark) : Bool :=
  reflect x (F a b).1 && reflect (F a b).2 y
def active (a b x y : Mark) : Bool :=
  decide (delta a b = 1 ∧ leftD a b x = 1 ∧ rightD a b y = 1)
def residual (a b x y : Mark) : Pair :=
  (delta a b ⊞ leftD a b x, delta a b ⊞ rightD a b y)

/-- The unordered pair of residual labels suffices for the simultaneous
    zero test, even if an opening pass exchanges the original two jobs. -/
theorem duty : ∀ a b x y : Mark,
    active a b x y = true ↔
      meet a b x y = true ∧ delta a b ≠ 0 ∧ residual a b x y = (0,0) := by
  decide

theorem active_return : ∀ a b x y : Mark, active a b x y = true →
    reflect a b = true ∧ meet a b x y = true ∧
    (leftOut a b x, rightOut a b y) = (a,b) ∧ residual a b x y = (0,0) := by
  decide

/-- Replace one whole side contact by identity in entrance-side port
    coordinates. On a selected active trial the route is unchanged.
    The omitted job records its opening Pauli only. -/
def omitLeft (a b y : Mark) : Pair := ((F a b).1, rightOut a b y)
def omitRight (a b x : Mark) : Pair := (leftOut a b x, (F a b).2)
def difference (p : Pair) : Mark := delta p.1 p.2

theorem omission : ∀ a b x y : Mark, active a b x y = true →
    (omitLeft a b y = (a ⊞ 2,b) ∧ difference (omitLeft a b y) = 3) ∧
    (omitRight a b x = (a,b ⊞ 2) ∧ difference (omitRight a b x) = 3) ∧
    (delta a b, delta a b ⊞ rightD a b y) = ((1,0) : Pair) ∧
    (delta a b ⊞ leftD a b x, delta a b) = ((0,1) : Pair) := by
  decide

/-- Exactly one exterior pair qualifies at difference 1. -/
theorem unique_exterior : ∀ a b x y : Mark,
    active a b x y = true ↔
      delta a b = 1 ∧ x = (F a b).1 ⊞ 1 ∧ y = (F a b).2 ⊞ 1 := by
  decide


/-! Count a complete six-class transition table, including the inputs
    that are outside the three classes used in the surviving run. -/
inductive Class where
  | u | v | zeroLow | zeroHigh | two | w
  deriving DecidableEq, Repr

open Class
def kind (a b : Mark) : Class :=
  if delta a b = 1 then (if a.val < 2 then u else v)
  else if delta a b = 0 then (if a.val < 2 then zeroLow else zeroHigh)
  else if delta a b = 2 then two else w

abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat

def four (f : Mark → Nat) : Nat := f 0 + f 1 + f 2 + f 3
def sixteen (f : Mark → Mark → Nat) : Nat := four fun x => four fun y => f x y
def count (a b : Mark) (c : Class) : Nat :=
  sixteen fun x y =>
    if meet a b x y && decide (kind (leftOut a b x) (rightOut a b y) = c)
    then 1 else 0
def row (a b : Mark) : Row :=
  (count a b u, count a b v, count a b zeroLow,
   count a b zeroHigh, count a b two, count a b w)
def table : Class → Row
  | u        => (1,0,0,0,0,0)
  | v        => (1,1,0,0,0,2)
  | zeroLow  => (0,0,1,1,2,0)
  | zeroHigh => (0,0,1,0,0,0)
  | two      => (0,0,1,0,1,0)
  | w        => (1,0,0,0,0,1)

theorem transition_table : ∀ a b : Mark, row a b = table (kind a b) := by decide

def meetings (a b : Mark) : Nat := sixteen fun x y => if meet a b x y then 1 else 0
def activeCount (a b : Mark) : Nat := sixteen fun x y => if active a b x y then 1 else 0

theorem active_count : ∀ a b : Mark, activeCount a b = if delta a b = 1 then 1 else 0 := by
  decide
theorem ordinary_count : ∀ a b : Mark, delta a b = 1 →
    meetings a b = (if a.val < 2 then 1 else 4) := by decide
theorem omitted_count : ∀ a b : Mark, delta a b = 3 →
    meetings a b = 2 ∧ activeCount a b = 0 := by decide

def starts (d : Mark) (f : Mark → Mark → Nat) : Nat :=
  sixteen fun a b => if delta a b = d then f a b else 0

/-- Cross-multiplied equalities. Four equiprobable starting pairs
    at each difference, each with sixteen equiprobable exterior pairs. -/
theorem equiprobable_starts :
    ∀ d : Mark, starts d (fun _ _ => 1) = 4 := by decide
theorem return_rates :
    starts 1 meetings * 32 = 5 * (4*16) ∧
    starts 3 meetings * 8 = 4*16 ∧
    starts 1 activeCount * 16 = 4*16 ∧
    starts 3 activeCount = 0 ∧
    (sixteen activeCount) * 64 = 16*16 := by decide

/-- Sum directly over selected old histories, including their unique
    previous qualifying exterior pair. No distributional substitution. -/
inductive Trial where
  | intact | left | right

def returned (s : Trial) (a b x y : Mark) : Pair :=
  match s with
  | Trial.intact => (leftOut a b x, rightOut a b y)
  | Trial.left => omitLeft a b y
  | Trial.right => omitRight a b x
def after (s : Trial) (f : Mark → Mark → Nat) : Nat :=
  sixteen fun a b => sixteen fun x y =>
    if active a b x y then
      let p := returned s a b x y
      f p.1 p.2
    else 0

theorem next_trial :
    after Trial.intact meetings = 10 ∧ after Trial.intact activeCount = 4 ∧
    after Trial.left meetings = 8 ∧ after Trial.left activeCount = 0 ∧
    after Trial.right meetings = 8 ∧ after Trial.right activeCount = 0 := by decide


/-! Consecutive-return counts. The surviving rows only access U,V,W.
    Every additional exterior pair multiplies the denominator by 16. -/
structure Tail where
  low : Nat
  high : Nat
  mixed : Nat
  deriving DecidableEq, Repr

def weight (rowData : Row) (p : Tail) : Nat :=
  let (l,h,_,_,_,m) := rowData
  l*p.low + h*p.high + m*p.mixed

def step (p : Tail) : Tail :=
  ⟨p.low, p.low + p.high + 2*p.mixed, p.low + p.mixed⟩

theorem step_from_table (p : Tail) :
    step p = ⟨weight (table u) p, weight (table v) p, weight (table w) p⟩ := by
  simp [step,weight,table]

def iterate (base : Tail) : Nat → Tail
  | 0 => base
  | n+1 => step (iterate base n)

def survive : Tail := ⟨1,1,1⟩
def thenActive : Tail := ⟨1,1,0⟩

theorem survival_formula (n : Nat) :
    iterate survive n = ⟨1,(n+1)*(n+1), n+1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate, ih]
    simp [step, Nat.add_mul, Nat.mul_add]
    omega

theorem active_formula (n : Nat) :
    iterate thenActive n = ⟨1,1+n*n,n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate, ih]
    simp [step, Nat.add_mul, Nat.mul_add]
    omega

/-- The intact start is half U and half V. The omitted one is W.
    Use doubled numerators on both sides for a common denominator. -/
def intactNumerator (x : Tail) := x.low+x.high
def omittedNumerator (x : Tail) := 2*x.mixed

theorem run_counts (n : Nat) :
    intactNumerator (iterate survive n) = 2+2*n+n*n ∧
    omittedNumerator (iterate survive n) = 2*(1+n) ∧
    intactNumerator (iterate thenActive n) = 2+n*n ∧
    omittedNumerator (iterate thenActive n) = 2*n := by
  rw [survival_formula, active_formula]
  simp [intactNumerator, omittedNumerator, Nat.add_mul, Nat.mul_add]
  omega

/-- Joint active counts favor intact at every length. -/
theorem more_joint (n : Nat) :
    omittedNumerator (iterate thenActive n) <
    intactNumerator (iterate thenActive n) := by
  rw [(run_counts n).2.2.1, (run_counts n).2.2.2]
  cases n with
  | zero => decide
  | succ n =>
    simp [Nat.add_mul, Nat.mul_add]
    omega

/-- Once one conditions on survival, the ordering reverses for n ≥ 2.
    The product inequality compares the two next-active fractions
    after canceling their common extra factor of 1/16. -/
theorem conditioned_reversal (n : Nat) (hn : 2 ≤ n) :
    intactNumerator (iterate thenActive n) * omittedNumerator (iterate survive n) <
    omittedNumerator (iterate thenActive n) * intactNumerator (iterate survive n) := by
  obtain ⟨a,b,c,d⟩ := run_counts n
  rw [a,b,c,d]
  have h : 2*2 ≤ n*n := Nat.mul_le_mul hn hn
  rw [show (2+n*n)*(2*(1+n)) = (2+n*n)*(1+n)*2 by ac_rfl,
      show 2*n*(2+2*n+n*n) = n*(2+2*n+n*n)*2 by ac_rfl]
  apply Nat.mul_lt_mul_of_pos_right _ (by decide : 0 < 2)
  simp only [Nat.two_mul, Nat.mul_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  omega



/-! Independent natural histories. Two active differences {1,alpha},
    the same mark mixer, and the same two equal reflecting pairs. -/
namespace Natural

def turn (a b : Mark) : Bool := reflect a b || decide (delta a b = 2)
def back (a b x y : Mark) : Bool :=
  turn x (F a b).1 && turn (F a b).2 y
def activeAt (d a b x y : Mark) : Bool :=
  decide ((d = 1 ∨ d = 2) ∧ delta a b = d ∧ leftD a b x = d ∧ rightD a b y = d)

theorem restoration : ∀ d a b x y : Mark, activeAt d a b x y = true →
    turn a b = true ∧ back a b x y = true ∧
    (leftOut a b x, rightOut a b y) = (a,b) ∧ residual a b x y = (0,0) := by decide

def classCount (d a b : Mark) : Nat :=
  sixteen fun x y => if activeAt d a b x y then 1 else 0

theorem joint : ∀ d a b : Mark, classCount d a b =
    if (d = 1 ∨ d = 2) ∧ delta a b = d then 1 else 0 := by decide

theorem marginal : ∀ d a : Mark, (d = 1 ∨ d = 2) →
    four (classCount d a) = 1 ∧ four (fun b => classCount d b a) = 1 := by decide

theorem disjoint : ∀ a b : Mark, classCount 1 a b * classCount 2 a b = 0 := by decide

def meetings2 (a b : Mark) : Nat :=
  sixteen fun x y => if back a b x y then 1 else 0

theorem natural_rates :
    sixteen (classCount 1) = 4 ∧ sixteen (classCount 2) = 4 ∧
    starts 1 meetings2 * 32 = 13 * (4*16) ∧
    starts 2 meetings2 * 32 = 12 * (4*16) ∧
    starts 1 (fun a b => classCount 1 a b + classCount 2 a b) = 4 ∧
    starts 2 (fun a b => classCount 1 a b + classCount 2 a b) = 4 := by decide

end Natural

/-! The writing port in the original law. No extra state is used.
    This section models only the classical controlled permutations. -/
namespace Writer

def first (a b : Mark) : Bool :=
  decide (a = 0 ∨ a = alpha (delta a b))

theorem port : ∀ (d : Mark) (i j : Bool), d ≠ 0 →
    first (chart d i j).1 (chart d i j).2 = !i := by decide

theorem swap : ∀ a b : Mark, delta a b ≠ 0 → first b a = !(first a b) := by decide

def leftWrites (a b x : Mark) : Bool := !(first x (F a b).1)
def rightWrites (a b y : Mark) : Bool := first (F a b).2 y

theorem identical_sides : ∀ a b x y : Mark, active a b x y = true →
    (x,(F a b).1) = ((F a b).2,y) ∧
    leftWrites a b x = !(rightWrites a b y) := by decide

def omitFocal (left : Bool) (a b x y : Mark) : Pair :=
  if left then
    (if leftWrites a b x then (F a b).1 else leftOut a b x, rightOut a b y)
  else
    (leftOut a b x, if rightWrites a b y then (F a b).2 else rightOut a b y)

theorem one_writer : ∀ a b x y : Mark, active a b x y = true →
    ((omitFocal true a b x y = (a,b) ∧ difference (omitFocal false a b x y) = 3) ∨
     (difference (omitFocal true a b x y) = 3 ∧ omitFocal false a b x y = (a,b))) := by
  decide

def sumChoices (f : Mark → Mark → Nat) : Nat :=
  sixteen fun a b => sixteen fun x y =>
    if active a b x y then
      let p := omitFocal true a b x y
      let q := omitFocal false a b x y
      f p.1 p.2 + f q.1 q.2
    else 0

/-- Four selected openings times two focal choices times sixteen
    equiprobable new inputs. A choice is fair independently of marks. -/
theorem fair_deletion :
    sumChoices meetings * 64 = 9 * (4*2*16) ∧
    sumChoices activeCount * 32 = 4*2*16 := by decide

theorem swap_offset : ∀ a b : Mark, delta a b = 1 →
    (b ⊞ 1, a ⊞ 1) = (a,b) := by decide

theorem no_symmetric_writer (rule : Mark → Mark → Bool)
    (exchange : ∀ a b : Mark, delta a b = 1 → rule b a = !(rule a b))
    (offset : ∀ a b : Mark, delta a b = 1 → rule (a ⊞ 1) (b ⊞ 1) = rule a b) :
    False := by
  have h : rule 0 1 = !(rule 0 1) :=
    (offset 1 0 (by decide)).trans (exchange 0 1 (by decide))
  cases s : rule 0 1 <;> simp [s] at h

end Writer


end Distinctions.Observer.Reunion
