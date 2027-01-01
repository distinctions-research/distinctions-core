module

public import Std

@[expose] public section

/- Finite algebra for "What a Past Must Carry".
   This file avoids any oracle beyond Lean's kernel. It does not attempt
   the measure, matrix-polynomial or asymptotic arguments of the paper. -/
namespace Carry
set_option maxHeartbeats 1500000

/-- Binary addition and multiplication in the field with two elements. -/
def add (a b : Bool) : Bool := xor a b
def mul (a b : Bool) : Bool := a && b

theorem cancel (a b : Bool) : add (add a b) b = a := by
  cases a <;> cases b <;> decide

theorem cancelLeft (a b : Bool) : add a (add a b) = b := by
  cases a <;> cases b <;> decide

theorem apart (a b : Bool) (h : a ≠ b) : b = !a := by
  revert h
  cases a <;> cases b <;> decide

def parity (a b c : Bool) : Bool := add (add a b) c

/-- Changing any one input changes the output for every setting of the
    other inputs. The value on the zero word is the only free convention. -/
theorem sensitive (f : Bool → Bool → Bool → Bool)
    (L : ∀ b c, f false b c ≠ f true b c)
    (M : ∀ a c, f a false c ≠ f a true c)
    (R : ∀ a b, f a b false ≠ f a b true) (a b c : Bool) :
    f a b c = add (f false false false) (parity a b c) := by
  have l (u v : Bool) : f true u v = !(f false u v) := apart _ _ (L u v)
  have m (u v : Bool) : f u true v = !(f u false v) := apart _ _ (M u v)
  have r (u v : Bool) : f u v true = !(f u v false) := apart _ _ (R u v)
  cases a <;> cases b <;> cases c <;> (try simp only [l, m, r]) <;>
    cases h : f false false false <;> decide

/-- Restoring a particular old answer by a native additive test fixes
    the corrective output uniquely, irrespective of the question. -/
theorem forced (y r q : Bool) (h : add r q = y) : r = add y q := by
  rw [← h, cancel]

abbrev Word := Bool × Bool
def pairAdd (a b : Word) : Word := (add a.1 b.1, add a.2 b.2)
def correction (l m r : Word) : Word :=
  (parity l.1 m.1 r.1,
   add (parity l.2 m.2 r.2) (if m.1 then l.1 else r.1))

theorem pairCancel (a b : Word) : pairAdd (pairAdd a b) b = a := by
  simp [pairAdd, cancel]

abbrev State (ι : Type) := ι → Word × Word

/-- Any two neighbor assignments over any set of ports. -/
def switch {ι : Type} (L R : ι → ι) (s : State ι) : State ι :=
  fun i => (pairAdd (s i).1 (correction (s (L i)).2 (s i).2 (s (R i)).2),
            (s i).2)

def swap {ι : Type} (s : State ι) : State ι :=
  fun i => ((s i).2, (s i).1)

def tick {ι : Type} (L R : ι → ι) (s : State ι) : State ι :=
  switch L R (swap s)
def back {ι : Type} (L R : ι → ι) (s : State ι) : State ι :=
  swap (switch L R s)

theorem twiceSwitch {ι : Type} (L R : ι → ι) (s : State ι) :
    switch L R (switch L R s) = s := by
  funext i
  simp [switch, pairCancel]

theorem twiceSwap {ι : Type} (s : State ι) : swap (swap s) = s := rfl

theorem undo {ι : Type} (L R : ι → ι) (s : State ι) :
    back L R (tick L R s) = s := by
  unfold back tick
  rw [twiceSwitch, twiceSwap]

theorem redo {ι : Type} (L R : ι → ι) (s : State ι) :
    tick L R (back L R s) = s := by
  unfold back tick
  rw [twiceSwap, twiceSwitch]

theorem reversal {ι : Type} (L R : ι → ι) (s : State ι) :
    switch L R (tick L R (switch L R s)) = back L R s := by
  unfold tick back
  rw [twiceSwitch]

theorem projection {ι : Type} (L R : ι → ι) (s : State ι) (i : ι) :
    ((tick L R s) i).1.1 =
      add (s i).2.1 (parity (s (L i)).1.1 (s i).1.1 (s (R i)).1.1) ∧
    ((tick L R s) i).2.1 = (s i).1.1 := by
  exact ⟨rfl, rfl⟩

/- A row of two paired columns. The coordinates in the first and
   second pair are the true A and B entries before any exchange. -/
abbrev Row := Word × Word

def reorient (s : Bool) (a : Word) : Word :=
  if s then (a.2, a.1) else a

def diff (a : Word) : Bool := add a.1 a.2
def gram (r : Row) : Bool := mul (diff r.1) (diff r.2)
def mixed (s t : Bool) (r : Row) : Bool :=
  mul (reorient s r.1).1 (reorient t r.2).2
def opposite (s t : Bool) (r : Row) : Bool :=
  mul (reorient t r.2).1 (reorient s r.1).2
def skew (s t : Bool) (r : Row) : Bool :=
  add (mixed s t r) (opposite s t r)

theorem gramUnchanged (s t : Bool) (r : Row) :
    gram (reorient s r.1, reorient t r.2) = gram r := by
  rcases r with ⟨⟨a,b⟩,⟨c,d⟩⟩
  cases s <;> cases t <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem skewEntry (s t : Bool) (r : Row) :
    skew s t r = add (skew false false r) (mul (gram r) (add s t)) := by
  rcases r with ⟨⟨a,b⟩,⟨c,d⟩⟩
  cases s <;> cases t <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

def total (f : Row → Bool) : List Row → Bool
| [] => false
| r::rs => add (f r) (total f rs)

theorem interchange (a b c d : Bool) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem distributive (a b c : Bool) :
    add (mul a c) (mul b c) = mul (add a b) c := by
  cases a <;> cases b <;> cases c <;> decide

theorem skewSum (s t : Bool) (rs : List Row) :
    total (skew s t) rs =
      add (total (mixed s t) rs) (total (opposite s t) rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [total, ih]
      exact interchange _ _ _ _

theorem skewAll (s t : Bool) (rs : List Row) :
    total (skew s t) rs = add (total (skew false false) rs)
      (mul (total gram rs) (add s t)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [total, ih, skewEntry s t r]
      rw [interchange, distributive]

/-- Z(i,j)+Z(j,i)=K(i,j)(s(i)+s(j)) for any number of paired rows
    whenever the unexchanged mixed Gram matrix is symmetric. -/
theorem relativeSwap (s t : Bool) (rs : List Row)
    (h : total (mixed false false) rs = total (opposite false false) rs) :
    add (total (mixed s t) rs) (total (opposite s t) rs) =
      mul (total gram rs) (add s t) := by
  rw [← skewSum, skewAll, skewSum, h]
  generalize total (opposite false false) rs = a
  generalize mul (total gram rs) (add s t) = b
  cases a <;> cases b <;> decide

/-- Connectivity via finite walks. -/
inductive Walk {ι : Type} (K : ι → ι → Bool) : ι → ι → Prop where
  | start (i : ι) : Walk K i i
  | next {i j k : ι} : Walk K i j → K j k = true → Walk K i k

theorem sameGap (a b c d : Bool) (h : add a b = add c d) : add a c = add b d := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Two solutions on a connected K graph differ by one global bit. -/
theorem globalFreedom {ι : Type} (K : ι → ι → Bool)
    (s t : ι → Bool) (o : ι) (conn : ∀ i, Walk K o i)
    (edge : ∀ i j, K i j = true → add (s i) (s j) = add (t i) (t j)) :
    ∃ b : Bool, ∀ i, add (s i) (t i) = b := by
  refine ⟨add (s o) (t o), ?_⟩
  intro i
  induction conn i with
  | start => rfl
  | next h e ih => exact (sameGap _ _ _ _ (edge _ _ e)).symm.trans ih


/- Abstract Cassini calculation. It applies inside the commutative
   algebra generated by a fixed binary matrix, with those algebra laws
   supplied. No matrix library is used here. -/
namespace Cassini
structure Ops (R : Type) where
  plus : R → R → R
  times : R → R → R
  zero : R
  one : R
  addComm (a b : R) : plus a b = plus b a
  addAssoc (a b c : R) : plus (plus a b) c = plus a (plus b c)
  addZero (a : R) : plus a zero = a
  addSelf (a : R) : plus a a = zero
  mulComm (a b : R) : times a b = times b a
  mulAssoc (a b c : R) : times (times a b) c = times a (times b c)
  mulZero (a : R) : times a zero = zero
  mulOne (a : R) : times a one = a
  dist (a b c : R) : times a (plus b c) = plus (times a b) (times a c)

variable {R : Type} (f : Ops R)

theorem shuffle (a b c d : R) :
    f.plus (f.plus a b) (f.plus c d) = f.plus (f.plus a c) (f.plus b d) := by
  rw [f.addAssoc, ← f.addAssoc b, f.addComm b c, f.addAssoc c, ← f.addAssoc]

theorem square (a b : R) :
    f.times (f.plus a b) (f.plus a b) = f.plus (f.times a a) (f.times b b) := by
  rw [f.dist, f.mulComm _ a, f.mulComm _ b, f.dist, f.dist, f.mulComm b a,
      f.addAssoc, ← f.addAssoc (f.times a b), f.addSelf, f.addComm f.zero, f.addZero]

def inv (p a b : R) : R :=
  f.plus (f.plus (f.times a a) (f.times b b)) (f.times p (f.times a b))

theorem advance (p a b : R) :
    inv f p b (f.plus a (f.times p b)) = inv f p a b := by
  unfold inv
  rw [square, ← f.mulAssoc p b (f.plus a (f.times p b)), f.dist,
      f.mulComm (f.times p b) a]
  rw [← f.mulAssoc a p b, f.mulComm a p, f.mulAssoc p a]
  rw [← f.addAssoc (f.times b b), shuffle, f.addSelf, f.addZero, f.addComm (f.times b b)]
  
def sequence (p : R) : Nat → R × R
| 0 => (f.zero, f.one)
| n+1 =>
    let z := sequence p n
    (z.2, f.plus z.1 (f.times p z.2))

theorem constant (p : R) (n : Nat) :
    inv f p (sequence f p n).1 (sequence f p n).2 = f.one := by
  induction n with
  | zero =>
      simp only [sequence, inv, f.mulZero, f.mulOne, f.addZero]
      rw [f.addComm, f.addZero]
  | succ n ih =>
      simp only [sequence]
      rw [advance, ih]

/-- P C = I + K with C = A B and K = (A+B)^2 in the aligned frame. -/
theorem mapEquation (p : R) (n : Nat) :
    let a := (sequence f p n).1
    let b := (sequence f p n).2
    f.times p (f.times a b) =
        f.plus f.one (f.times (f.plus a b) (f.plus a b)) := by
  dsimp only
  rw [square, f.addComm f.one, ← constant f p n]
  unfold inv
  rw [← f.addAssoc, f.addSelf, f.addComm f.zero, f.addZero]

end Cassini
end Carry

/- A finite certificate for the eight lowest coefficients used in the
   odd-cycle connectivity argument. The map from Laurent polynomials
   to these truncated words is a separate pencil-and-paper step. -/
namespace Carry.Prefix

def move (p : BitVec 8 × BitVec 8) : BitVec 8 × BitVec 8 :=
  (p.1 ^^^ (p.1 <<< 1) ^^^ (p.1 <<< 2) ^^^ (p.2 <<< 1), p.1 <<< 1)

def state : Nat → BitVec 8 × BitVec 8
| 0 => (1,0)
| n+1 => move (state n)

def output (n : Nat) := (state n).1 ^^^ (state n).2

theorem entry : state 4 = (0x55,0xd6) := by decide

theorem returns (n : Nat) : state (12+n) = state (4+n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    exact congrArg move ih

theorem table :
    [1,2,3,4,5,6,7,8,9,10,11].map output =
    [0x05,0x1f,0x49,0x83,0xad,0x4f,0x59,0xb3,0x7d,0xbf,0xc9] := by decide

end Carry.Prefix

/- Uniqueness of a sparse row reconstructed from a linear image.
   A list can name a support with repetitions. The length bound is an
   upper bound on its size. No enumeration of all ports is needed. -/
namespace Carry.Sparse
variable {ι κ : Type}

def plus {α : Type} (x y : α → Bool) := fun i => add (x i) (y i)

def small (d : Nat) (x : ι → Bool) : Prop :=
  ∃ l : List ι, l.length ≤ d ∧ ∀ i, x i = true → i ∈ l

theorem support (d : Nat) (x y : ι → Bool) (hx : small d x) (hy : small d y) :
    small (2*d) (plus x y) := by
  obtain ⟨a, ha, ax⟩ := hx
  obtain ⟨b, hb, by'⟩ := hy
  refine ⟨a ++ b, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · intro i h
    apply List.mem_append.mpr
    cases e : x i with
    | true => exact Or.inl (ax i e)
    | false =>
      apply Or.inr
      apply by' i
      simpa [plus, add, e] using h

theorem unique (L : (ι → Bool) → (κ → Bool)) (d : Nat)
    (linear : ∀ x y, L (plus x y) = plus (L x) (L y))
    (kernel : ∀ z, small (2*d) z → (∀ j, L z j = false) → ∀ i, z i = false)
    (x y : ι → Bool) (hx : small d x) (hy : small d y) (h : L x = L y) :
    x = y := by
  have hz : ∀ j, L (plus x y) j = false := by
    intro j
    rw [linear, h]
    simp [plus, add]
  funext i
  have e := kernel _ (support d x y hx hy) hz i
  unfold plus at e
  cases ex : x i <;> cases ey : y i <;> simp [ex, ey, add] at e ⊢

end Carry.Sparse
