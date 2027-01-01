module

public import Std

@[expose] public section

/-!
Finite part of the three-port comparison. Lean 4.19 with Std.
D is (0,0). We use horizontal coordinate k+4 so every point visited
by time four has a natural coordinate. A contact is tested before
the gate on that date. Frame words represent Paulis modulo phase.

The distributional input is the parity relation E1(2) xor E2(2) = b
and uniformity of six other binary coordinates together with eight
independent colors. These are hypotheses for using the counts, not
an assertion about an infinite field. The proofs below include the
otherwise irrelevant outer two parities at depth three. No values
of those parities affect the result.
-/
namespace Distinctions.Observer.Lost.Pairing

inductive Port where
  | R | L | W
  deriving DecidableEq, Repr

/-- A symbolic Pauli contribution. Flat means 11 on straight nonwait
    flights. Idle contributes 00. A named turn contributes 01 or 10. -/
inductive Pulse where
  | D | A | C | E2 | Y | Z | E1 | J | outerL | outerR | flat | idle
  deriving DecidableEq, Repr

open Port Pulse
def cycle : Port → Port
  | R => L
  | L => W
  | W => R

def gate (p : Port) (turn : Bool) (name : Pulse) : Port × Pulse :=
  if turn then (cycle p, name)
  else (p, if p = W then idle else flat)

def flight (s t : Nat) : Port → Nat × Nat
  | R => (s+1,t+1)
  | L => (s-1,t+1)
  | W => (s,t+2)

theorem port_inverse (p : Port) : cycle (cycle (cycle p)) = p := by cases p <;> rfl

structure Field where
  b : Bool
  a : Bool
  c : Bool
  x : Bool
  y : Bool
  z : Bool
  j : Bool
  farL : Bool
  farR : Bool

def lookup (f : Field) (s t : Nat) : Bool × Pulse :=
  match t,s with
  | 0,4 => (true,D)
  | 1,3 => (f.a,A)
  | 1,5 => (f.c,C)
  | 2,2 => (f.x ^^ f.b,E2)
  | 2,4 => (f.y,Y)
  | 2,6 => (f.z,Z)
  | 3,1 => (f.farL,outerL)
  | 3,3 => (f.x,E1)
  | 3,5 => (f.j,J)
  | 3,7 => (f.farR,outerR)
  | _,_ => (false,idle)

theorem early_relation (f : Field) :
    (lookup f 3 3).1 ^^ (lookup f 2 2).1 = f.b := by
  change f.x ^^ (f.x ^^ f.b) = f.b
  cases f.x <;> cases f.b <;> decide

structure Visit where
  s : Nat
  t : Nat
  p : Port
  pulses : List Pulse

def advance (f : Field) (v : Visit) : Visit :=
  let command := lookup f v.s v.t
  let action := gate v.p command.1 command.2
  let loc := flight v.s v.t action.1
  ⟨loc.1,loc.2,action.1,action.2 :: v.pulses⟩

/-- Exactly four subsequent visits suffice since every flight costs
    at least one depth step. Drop those beyond the deadline. -/
def trail (f : Field) (p : Port) : List Visit :=
  let v₁ := advance f ⟨4,0,p,[]⟩
  let v₂ := advance f v₁
  let v₃ := advance f v₂
  let v₄ := advance f v₃
  [v₁,v₂,v₃,v₄].filter (fun v => v.t ≤ 4)

structure Hit where
  s : Nat
  t : Nat
  left : List Pulse
  right : List Pulse
  deriving DecidableEq, Repr

def meetings (f : Field) : List Hit :=
  (trail f R).flatMap fun l =>
    (trail f W).filterMap fun r =>
      if l.s = r.s ∧ l.t = r.t then some ⟨l.s,l.t,l.pulses,r.pulses⟩ else none

/-- Explicit chronological possibilities, with pulse lists shown
    most recent first. The center offers two ways for W to arrive. -/
def early : Hit := ⟨3,3,[A,D],[flat,C,D]⟩
def centerWait : Hit := ⟨4,4,[E1,A,D],[Y,C,D]⟩
def centerFly : Hit := ⟨4,4,[E1,A,D],[flat,Z,flat,D]⟩
def added : Hit := ⟨2,4,[E2,flat,D],[flat,flat,C,D]⟩

def plan (b a c x y z j : Bool) : List Hit :=
  if a && c && !y then [early]
  else if a && x && c && y then [centerWait]
  else if a && x && !c && z && !j then [centerFly]
  else if b && !a && c && !x && !y then [added]
  else []

theorem itineraries : ∀ b a c x y z j l r : Bool,
    meetings ⟨b,a,c,x,y,z,j,l,r⟩ = plan b a c x y z j := by decide

theorem monotone : ∀ a c x y z j : Bool,
    plan true a c x y z j = plan false a c x y z j ++
      (if !a && c && !x && !y then [added] else []) := by decide


/-! The first Pauli component is the complementary color of a turn.
    The second component is its complement. Outer names are not on
    a shared itinerary, so any fixed color suffices for those names. -/
abbrev Word := Bool × Bool
def imprint (r v : Bool) : Word := (r,r ^^ v)
def add (p q : Word) : Word := (p.1 ^^ q.1,p.2 ^^ q.2)
def zero : Word := (false,false)
def pulse (col : Pulse → Bool) (p : Pulse) : Word :=
  match p with
  | idle => zero
  | flat => (true,true)
  | _ => imprint (col p) true

theorem imprint_parity : ∀ r v : Bool, (imprint r v).1 ^^ (imprint r v).2 = v := by decide

def frame (col : Pulse → Bool) : List Pulse → Word
  | [] => zero
  | w::ws => add (pulse col w) (frame col ws)
def delivered (col : Pulse → Bool) (h : Hit) : Bool :=
  (frame col h.left == zero) && (frame col h.right == zero)

theorem early_test (col : Pulse → Bool) :
    delivered col early = ((col A == col D) && (col C != col D)) := by
  unfold delivered
  simp only [early, frame, pulse, imprint, add, zero]
  cases col A <;> cases col C <;> cases col D <;> decide

theorem added_test (col : Pulse → Bool) :
    delivered col added = ((col E2 != col D) && (col C == col D)) := by
  unfold delivered
  simp only [added, frame, pulse, imprint, add, zero]
  cases col E2 <;> cases col C <;> cases col D <;> decide

theorem center_test (col : Pulse → Bool) :
    delivered col centerWait = false ∧ delivered col centerFly = false := by
  have h : frame col [E1,A,D] ≠ zero := by
    simp only [frame, pulse, imprint, add, zero]
    cases col E1 <;> cases col A <;> cases col D <;> decide
  simp [delivered,centerWait,centerFly,h]

theorem one_meeting : ∀ b a c x y z j : Bool,
    (plan b a c x y z j).length ≤ 1 := by decide

/-- A paired toggle may change all other colors and either outside
    parity. Preserving the three early colors is enough. -/
theorem coupled (a c x y z j l r l' r' : Bool)
    (col col' : Pulse → Bool)
    (d0 : col D = col' D) (d1 : col A = col' A) (d2 : col C = col' C) :
    (meetings ⟨true,a,c,x,y,z,j,l',r'⟩).filter (delivered col') =
    (meetings ⟨false,a,c,x,y,z,j,l,r⟩).filter (delivered col) ++
      (if !a && c && !x && !y && delivered col' added then [added] else []) := by
  rw [itineraries, itineraries, monotone, List.filter_append]
  have eq : (plan false a c x y z j).filter (delivered col') =
      (plan false a c x y z j).filter (delivered col) := by
    unfold plan
    split
    · simp [List.filter_cons,early_test,d0,d1,d2]
    split
    · simp [List.filter_cons,(center_test col').1,(center_test col).1]
    split
    · simp [List.filter_cons,(center_test col').2,(center_test col).2]
    · simp
  rw [eq]
  cases (!a && c && !x && !y) <;> simp [List.filter_cons]
/-! Counts over the 64 free parity assignments at fixed b.
    For early and added the tests use three of the eight colors,
    hence exactly five other free color coordinates. -/
def both (f : Bool → Nat) := f false + f true
def count (b : Bool) (predicate : Hit → Bool) : Nat :=
  both fun a => both fun c => both fun x => both fun y => both fun z => both fun j =>
    if (plan b a c x y z j).any predicate then 1 else 0

def isEarly (h : Hit) := decide (h.s = 3 ∧ h.t = 3)
def isCenter (h : Hit) := decide (h.s = 4 ∧ h.t = 4)
def isAdded (h : Hit) := decide (h.s = 2 ∧ h.t = 4)

theorem parity_counts : ∀ b : Bool,
    count b isEarly = 8 ∧ count b isCenter = 6 ∧
    count b isAdded = (if b then 4 else 0) ∧
    count b (fun _ => true) = (if b then 18 else 14) := by decide

def triples (f : Bool → Bool → Bool → Bool) : Nat :=
  both fun d => both fun u => both fun v => if f d u v then 1 else 0
def earlyColors := triples (fun d a c => (a == d) && (c != d)) * 2^5
def addedColors := triples (fun d x c => (x != d) && (c == d)) * 2^5
theorem color_counts : earlyColors = 64 ∧ addedColors = 64 := by decide

theorem complete_counts (b : Bool) :
    count b isEarly * 256 = 2048 ∧
    count b isCenter * 256 = 1536 ∧
    count b isAdded * 256 = (if b then 1024 else 0) ∧
    count b isEarly * earlyColors + count b isAdded * addedColors =
      (if b then 768 else 512) := by
  obtain ⟨e,c,d,_⟩ := parity_counts b
  rw [e,c,d,color_counts.1,color_counts.2]
  cases b <;> decide


/-! Difference propagation from two adjacent omissions.
    Offset the column by 8 and depth by 2. The all-zero incident
    difference is forced by matching histories before (-2,-2).
    Only the finite backward cones of the eight samples are needed. -/
namespace Toggle

structure Node where
  e : Bool
  f : Bool
  h : Bool
  g : Bool
  deriving DecidableEq, Repr

def joint (p : Node) (u v fault : Bool) : Node :=
  let z := p.e ^^ p.h ^^ u
  let w := p.f ^^ p.g ^^ v ^^ fault
  ⟨p.f ^^ w,p.e ^^ z,z,w⟩

def diff (p q : Node) : Node := ⟨p.e ^^ q.e,p.f ^^ q.f,p.h ^^ q.h,p.g ^^ q.g⟩

theorem linear : ∀ e f h g u v t a b c d x y k : Bool,
    diff (joint ⟨e,f,h,g⟩ u v t) (joint ⟨a,b,c,d⟩ x y k) =
      joint (diff ⟨e,f,h,g⟩ ⟨a,b,c,d⟩) (u ^^ x) (v ^^ y) (t ^^ k) := by
  intro e f h g u v t a b c d x y k
  simp only [diff, joint]
  simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

def state : Nat → Nat → Node
  | 0, _ => ⟨false,false,false,false⟩
  | t+1, s =>
    let p := state t s
    let left := state t (s-1)
    if s%2 = t%2 then joint p left.h left.g (decide (t < 2 ∧ s = 6+t))
    else p
def pair (t s : Nat) : Word := ((state t s).e, (state t s).f)
def parity (t s : Nat) := (state t s).e ^^ (state t s).f

theorem first_colors :
    pair 2 8 = zero ∧ pair 3 7 = zero ∧ pair 3 9 = zero ∧ pair 4 8 = zero := by
  decide

theorem only_E2 :
    [parity 2 8, parity 3 7, parity 3 9, parity 4 6,
     parity 4 8, parity 4 10, parity 5 7, parity 5 9] =
    [false,false,false,true,false,false,false,false] := by decide

end Toggle

end Distinctions.Observer.Lost.Pairing


/-!
Routing, finite counting results. Lean 4.19.0 and Std.

The character factors, embeddings, and the implications of exact quantum
delivery are written proofs in the accompanying paper. This file checks
their finite consequences. In particular the grouped words argument only
assumes the single-coordinate obstruction. The multiplicity statements
use Nat counts, not matrices over the complex numbers.
-/

namespace Distinctions.Observer.Lost.Routing

section History
variable {α β : Type}

/-- The side response may depend on the entire history. -/
def EdgeBlind (response : List α → β) : Prop :=
  ∀ (left right : List α) (a b : α),
  response (left ++ a :: right) = response (left ++ b :: right)

theorem history_aux (response : List α → β) (h : EdgeBlind response)
    (xs ys : List α) (same : xs.length = ys.length) (pre : List α) :
    response (pre ++ xs) = response (pre ++ ys) := by
  induction xs generalizing pre ys with
  | nil =>
    have : ys = [] := by simpa using same.symm
    rw [this]
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      rw [h pre xs x y]
      have h' := ih ys (by simpa using same) (pre ++ [y])
      simpa using h'

theorem connected (response : List α → β) (h : EdgeBlind response)
    (xs ys : List α) (same : xs.length = ys.length) :
    response xs = response ys := by
  simpa using history_aux response h xs ys same []

theorem broken_square (response : List α → β) (x y : α)
    (change : response [x,x] ≠ response [y,y]) :
    response [x,x] ≠ response [x,y] ∨ response [x,y] ≠ response [y,y] := by
  by_cases a : response [x,x] = response [x,y]
  · exact Or.inr (fun b => change (a.trans b))
  · exact Or.inl a
end History

/-- c complete regular copies, D work dimension, m helper dimension,
    s occupied, t supported conclusive outcomes. -/
def Fits (D c m s t : Nat) : Prop :=
  t ≤ s ∧ D*t + c*(s-t) ≤ c*m

theorem no_character (D m s t : Nat) (pos : 0 < D) (h : Fits D 0 m s t) :
    t = 0 := by
  have h' : D*t = 0 := by simpa using h.2
  cases t with
  | zero => rfl
  | succ k => rw [Nat.mul_succ] at h'; omega

theorem perfect (D c m s : Nat) : Fits D c m s s ↔ D*s ≤ c*m := by
  simp [Fits]

theorem qubit_swap (m s t : Nat) :
    Fits 4 1 m s t ↔ t ≤ s ∧ s + 3*t ≤ m := by
  unfold Fits
  omega

theorem qubit_cycle (m s t : Nat) :
    Fits 8 2 m s t ↔ t ≤ s ∧ s + 3*t ≤ m := by
  unfold Fits
  omega

theorem optimum (m s : Nat) (hs : s ≤ m) :
    let k := min s ((m-s)/3)
    Fits 8 2 m s k ∧ (∀ t, Fits 8 2 m s t → t ≤ k) := by
  dsimp
  simp only [qubit_cycle]
  refine ⟨?_, ?_⟩
  · omega
  intro t h
  omega

theorem optimal_swap (m s : Nat) (hs : s ≤ m) :
    let k := min s ((m-s)/3)
    Fits 4 1 m s k ∧ (∀ t, Fits 4 1 m s t → t ≤ k) := by
  dsimp
  simp only [qubit_swap]
  refine ⟨?_, ?_⟩
  · omega
  intro t h
  omega

/-- For the triplet routing construction the target signs + and -
    each occur j times. Within each such group h transposed pairs get
    exponents 0 and the target sign. All other slots get the opposite
    sign. On squaring the exponents add modulo three. -/
theorem cycle_match (r j : Nat) (lo : 2*r ≤ j) (hi : 3*j ≤ 8*r) :
    let h := j - 2*r
    2*h ≤ j ∧ h + (j-2*h) = 2*r ∧ 8*r-2*j+2*h = 4*r := by
  dsimp
  omega

theorem cycle_pair (b : Nat) (h : b < 3) :
    (0+b)%3 = b ∧ (b+0)%3 = b ∧ ((3-b)+(3-b))%3 = b := by
  omega

/-- Growing triplet bundles. The zero-trace deficit is t. The
    multiplicities for the next bundle follow by convolution with
    (4,2,2). -/
theorem cycle_step (r j t : Nat) (h : 3*j + t = 8*r)
    (ht : t ≤ 2*r) :
    let j' := 2*(8*r-2*j) + 6*j
    3*j' + 2*t = 8*(8*r) ∧ 2*t ≤ 2*(8*r) ∧ 2*(8*r) ≤ j' := by
  dsimp
  omega

theorem cycle_counts (k : Nat) :
    ∃ j, 3*j + 2^(k+1) = 8*8^k ∧ 2^(k+1) ≤ 2*8^k ∧ 2*8^k ≤ j := by
  induction k with
  | zero => exact ⟨2, by decide⟩
  | succ k ih =>
    obtain ⟨j,h,h',_⟩ := ih
    have g := cycle_step _ _ _ h h'
    refine ⟨2*(8*8^k-2*j)+6*j, ?_⟩
    dsimp at g
    rw [Nat.pow_succ 2 (k+1), Nat.pow_succ 8 k]
    omega

/-- Swap construction. The desired negative space has size 2*u.
    Pair its slots and put one negative on each pair. On the remaining
    slots put r-u fixed negatives. -/
theorem swap_match (r u : Nat) (h : u ≤ r) :
    u + (r-u) = r ∧ r-u ≤ 4*r-2*u ∧
    u + (4*r-2*u-(r-u)) = 3*r := by
  omega

theorem swap_counts (k : Nat) :
    ∃ u, 4*(4^k-2^k) = 4*u ∧ u ≤ 4^k := by
  exact ⟨_, rfl, Nat.sub_le _ _⟩


/-- Four negative signs for each mixed history. In the target-positive
    block the mixed histories agree. In the target-negative block they
    are opposite. Each block therefore has two negative signs. -/
theorem mixed_counts (a b : Nat) (hb : b ≤ 4)
    (hm : a+b = 4) (hn : a+(4-b) = 4) : a = 2 ∧ b = 2 := by
  omega

/-- Scaled by four before averaging. Positive-block bound is three
    constant contributions plus three per negative sign. Negative-block
    bound is one. Together ten units out of sixteen, attained by
    Bell amplitude magnitudes 1,1,1/2,1/2. -/
theorem mixed_fidelity_units :
    (3+3*2)+1 = 4+4+1+1 ∧ (3+3*2+1)*8 = 5*16 := by
  decide

end Distinctions.Observer.Lost.Routing

/- Finite reduction from the last section. Physical route shapes and
the independence and ranks of the binary coordinates are paper inputs. -/
namespace Distinctions.Observer.Lost.HeadOn

-- a at (−1,1), u at (−2,2), r at (−1,3), z at (−2,4), y at (−1,5).
-- b = u xor r and i is the center bit at physical depth six.
theorem flatten (a u r z y b i v h : Bool)
    (hu : (u ^^ r) = b)
    (hz : ((y ^^ r) ^^ a) = (z ^^ u))
    (hv : (r ^^ a) = ((h ^^ v) ^^ true))
    (hi : (y ^^ r) = ((i ^^ h) ^^ v)) :
    y = ((z ^^ a) ^^ b) ∧ i = ((true ^^ z) ^^ b) := by
  have one : y = ((z ^^ a) ^^ b) := by
    revert hu hz
    clear hi hv
    cases a <;> cases u <;> cases r <;> cases z <;> cases y <;> cases b <;> decide
  have two : i = ((true ^^ y) ^^ a) := by
    revert hv hi
    clear hu hz one
    cases a <;> cases r <;> cases y <;> cases i <;> cases v <;> cases h <;> decide
  constructor
  · exact one
  · rw [two,one]
    cases a <;> cases z <;> cases b <;> rfl

-- In the forward order A forces a=z=0. B either goes straight at
-- center or must have turned at (−1,5) in its final rightward approach.
theorem forward (a z y i b : Bool)
    (hy : y = ((z ^^ a) ^^ b)) (hi : i = ((true ^^ z) ^^ b))
    (ha : a = false) (hz : z = false)
    (hb : i = false ∨ y = true) : b = true := by
  subst a; subst z; subst y; subst i
  cases b <;> simp_all

-- In reverse order B forces r=0 and z=1. A can start with a
-- straight and turn at depth two, or wait twice and leave at five.
theorem backward (a u r z y b : Bool)
    (hu : (u ^^ r) = b) (hy : y = ((z ^^ a) ^^ b))
    (hr : r = false) (hz : z = true)
    (ha : u = true ∨ (a = true ∧ y = true)) : b = true := by
  subst r; subst z; subst y
  cases a <;> cases u <;> cases b <;> simp_all

-- Rates on a common denominator, from the conditional rank lists.
theorem counts :
    2^5 + 2^3 + 2^3 + 2^1 + 2^1 + 2^2 = (56 : Nat) ∧
    56 + 2^2 = (60 : Nat) ∧
    1 + 2 + 4 + 16 + 16 = (39 : Nat) ∧
    (1 + 2) * 52 = (4 * 39 : Nat) := by decide

-- Paired controls have the same first outward turn. The next
-- observation on the returning ray flips, excluding joint success.
theorem no_shared_success (x y : Bool) (toggle : y = !x)
    (old : x = false) (new : y = false) : False := by
  subst x; subst y; contradiction

end Distinctions.Observer.Lost.HeadOn
