module

public import Std

@[expose] public section

/-!
# Recursion C30 • When the other job finishes

Exact order mechanism of sections 01, 03, 05–07. A physical qudit amplitude
has two components. Multiplication by i is the quarter turn (-y,x).
The controlled gate uses involutive negation and preservation of zero.
Where addition is needed, the laws used are explicit hypotheses.
The proofs do not use numerical approximations. The index I can include all spectators, multiplicities in
each sign sector, and an arbitrary entangled reference.

The old sign is stored in the coherent sector s, with false = +1 and
true = -1. In this frame exp(-i π T / 4), up to a common exp(i π / 4),
is the identity in the positive sector and a quarter turn in the negative
sector. We prove equality of every amplitude, including the returned
orientation bit. No sum over signs or selection of an observed sign occurs.

The gate proof uses the sign sector basis and exchange parities of
outlet amplitudes. We derive the local sign intertwining, symmetry of
the outlet loss operator, and exchange at every generator power. Analytic convergence, the waiting
law, and eventual release remain outside this formal proof.
-/

namespace Recursion.C30.Order

structure Amplitude (R : Type) where
  re : R
  im : R

variable {R I : Type} [Neg R]

def quarter (z : Amplitude R) : Amplitude R := ⟨-z.im, z.re⟩

theorem fourTurns (negNeg : ∀ x : R, -(-x) = x) (z : Amplitude R) :
    quarter (quarter (quarter (quarter z))) = z := by
  cases z
  simp [quarter, negNeg]

theorem fourIndices (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  match k with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr (.inl rfl))
  | 3 => exact .inr (.inr (.inr rfl))

abbrev Visitor (R : Type) := Fin 4 → Amplitude R

/-- For a cyclic forward shift, output k carries the previous amplitude. -/
def prev : Fin 4 → Fin 4
  | 0 => 3
  | 1 => 0
  | 2 => 1
  | 3 => 2

def shift (v : Visitor R) : Visitor R := fun k => v (prev k)

/-- The diagonal phase operation uses the powers of i, in order. -/
def phase (v : Visitor R) : Visitor R
  | 0 => v 0
  | 1 => quarter (v 1)
  | 2 => quarter (quarter (v 2))
  | 3 => quarter (quarter (quarter (v 3)))

/-- ZX = i XZ on every input amplitude, including the wrap at 3 → 0. -/
theorem weyl (negNeg : ∀ x : R, -(-x) = x) (v : Visitor R) :
    phase (shift v) = fun k => quarter (shift (phase v) k) := by
  funext k
  have cases4 := fourIndices k
  rcases cases4 with rfl | rfl | rfl | rfl
  · exact (fourTurns negNeg (v 3)).symm
  · rfl
  · rfl
  · rfl

/-- The visitor performs two different operations. No extra phase
    conditioned on the old sector is included in this definition. -/
def ordered (m : Bool) (v : Visitor R) : Visitor R :=
  if m then phase (shift v) else shift (phase v)

def oldGate (s : Bool) (z : Amplitude R) : Amplitude R :=
  if s then quarter z else z

theorem orderedGate (negNeg : ∀ x : R, -(-x) = x) (s : Bool) (v : Visitor R) :
    ordered s v = fun k => oldGate s (shift (phase v) k) := by
  cases s
  · rfl
  · exact weyl negNeg v

abbrev Input (I R : Type) := I → Bool → Visitor R
abbrev Held (I R : Type) := I → Bool → Bool → Visitor R

/-- Controlled NOT on the selector m. This is a permutation on all
    amplitudes and can be used both for admission and for discharge. -/
def toggle (v : Held I R) : Held I R :=
  fun i s m => v i s (if s then !m else m)

omit [Neg R] in
theorem toggleTwice (v : Held I R) : toggle (toggle v) = v := by
  funext i s m
  cases s <;> cases m <;> rfl

/-- During the work, the visitor can use only its orientation m. -/
def work (v : Held I R) : Held I R :=
  fun i s m => ordered m (v i s m)

/-- A useful identity even before assuming a ready orientation. -/
theorem wholeSpace (v : Held I R) (i : I) (s m : Bool) :
    toggle (work (toggle v)) i s m =
      ordered (if s then !m else m) (v i s m) := by
  cases s <;> cases m <;> rfl

variable [Zero R]

def blank : Visitor R := fun _ => ⟨0,0⟩

def prepare (v : Input I R) : Held I R :=
  fun i s m => if m then blank else v i s

def target (v : Input I R) : Input I R :=
  fun i s k => oldGate s (shift (phase (v i s)) k)

theorem orderedBlank (negZero : -(0 : R) = 0) (m : Bool) :
    ordered m (blank : Visitor R) = blank := by
  funext k
  have cases4 := fourIndices k
  rcases cases4 with rfl | rfl | rfl | rfl <;> cases m <;>
    simp [ordered, phase, shift, prev, blank, quarter, negZero]

/-- Exact joint gate and coherent return of the ready selector for all
    inputs, including inputs with arbitrary reference correlations. -/
theorem jointGate (negNeg : ∀ x : R, -(-x) = x) (negZero : -(0 : R) = 0)
    (v : Input I R) :
    toggle (work (toggle (prepare v))) = prepare (target v) := by
  funext i s m
  rw [wholeSpace]
  cases m
  · cases s <;> exact orderedGate negNeg _ _
  · exact orderedBlank negZero _

/- The unequal-level outlet. Its HL term has completed both visitor
operations. Its LH term must still perform the second move on discharge.
The free maps a,b stand for multiplication by the two complex path
amplitudes at a fixed time, with the shared row normalization included.
Only preservation of zero is needed from these maps. -/

inductive Stage where
  | half
  | full

def first (m : Bool) (v : Visitor R) : Visitor R :=
  if m then shift v else phase v

def second (m : Bool) (v : Visitor R) : Visitor R :=
  if m then phase v else shift v

def traveled (m : Bool) (j : Stage) (v : Visitor R) : Visitor R :=
  match j with
  | .half => first m v
  | .full => second m (first m v)

def discharge (m : Bool) (j : Stage) (v : Visitor R) : Visitor R :=
  match j with
  | .half => second m v
  | .full => v

omit [Zero R] in
theorem finish (m : Bool) (j : Stage) (v : Visitor R) :
    discharge m j (traveled m j v) = ordered m v := by
  cases j <;> cases m <;> rfl

def opposite (v : Amplitude R) : Amplitude R :=
  ⟨-v.re, -v.im⟩

def correct (anti s : Bool) (v : Amplitude R) : Amplitude R :=
  if anti && s then opposite v else v

variable [Add R]

def row (anti : Bool) (x y : Amplitude R) : Amplitude R :=
  let z := if anti then opposite y else y
  ⟨x.re + z.re, x.im + z.im⟩

omit [Zero R] in
theorem swappedRow (negNeg : ∀ x : R, -(-x) = x)
    (addComm : ∀ x y : R, x + y = y + x)
    (negAdd : ∀ x y : R, -(x+y) = -x + -y)
    (anti s : Bool) (x y : Amplitude R) :
    correct anti s (row anti (if s then y else x) (if s then x else y)) =
      row anti x y := by
  cases s
  · cases anti <;> rfl
  · cases anti <;> simp [correct, row, opposite, negAdd, negNeg, addComm]

abbrev Weight (R : Type) := Amplitude R → Amplitude R

/-- The amplitude exchange s ↦ (b,a) in place of (a,b) is precisely
    the dynamical hypothesis from exchange symmetry in section 07. -/
def physicalRow (anti : Bool) (a b : Weight R) (v : Held I R) : Held I R :=
  fun i s m k =>
    let hl := discharge m .full (traveled m .full (v i s m)) k
    let lh := discharge m .half (traveled m .half (v i s m)) k
    let x := if s then b hl else a hl
    let y := if s then a lh else b lh
    correct anti s (row anti x y)

def weighted (anti : Bool) (a b : Weight R) (z : Amplitude R) : Amplitude R :=
  row anti (a z) (b z)

omit [Zero R] in
theorem physicalReduction (negNeg : ∀ x : R, -(-x) = x)
    (addComm : ∀ x y : R, x + y = y + x)
    (negAdd : ∀ x y : R, -(x+y) = -x + -y)
    (anti : Bool) (a b : Weight R) (v : Held I R) (i : I) (s m : Bool) (k : Fin 4) :
    physicalRow anti a b v i s m k = weighted anti a b (work v i s m k) := by
  simp only [physicalRow, finish]
  exact swappedRow negNeg addComm negAdd anti s _ _

/-- The amplitude of the released job at every mixed outlet, for
    either exchange parity and every choice of the two path weights.
    With zero-preserving weights both the ready and unused selector
    amplitudes match the ideal gate and the selector is returned. -/
theorem mixedOutlet (negNeg : ∀ x : R, -(-x) = x) (negZero : -(0 : R) = 0)
    (addComm : ∀ x y : R, x + y = y + x)
    (negAdd : ∀ x y : R, -(x+y) = -x + -y)
    (zeroAdd : (0 : R) + 0 = 0)
    (anti : Bool) (a b : Weight R)
    (a0 : a ⟨0,0⟩ = ⟨0,0⟩) (b0 : b ⟨0,0⟩ = ⟨0,0⟩) (v : Input I R) :
    toggle (physicalRow anti a b (toggle (prepare v))) =
    prepare (fun i s k => weighted anti a b (target v i s k)) := by
  funext i s m k
  change physicalRow anti a b (toggle (prepare v)) i s (if s then !m else m) k = _
  rw [physicalReduction negNeg addComm negAdd]
  change weighted anti a b (toggle (work (toggle (prepare v))) i s m k) = _
  rw [jointGate negNeg negZero]
  cases m
  · rfl
  · cases anti <;> simp [weighted, prepare, blank, row, opposite, a0, b0, negZero, zeroAdd]

/- The sign conversion at the double opening.
   A now denotes an amplitude or a whole vector of spectator amplitudes.
   The function h is halving on physical amplitudes. Only its oddness
   is needed for the intertwining. The binary Hadamard rows are written
   out, with the CZ minus sign at input 11 included before either sum. -/
section Opening

variable {A : Type} [Neg A] [Add A]

abbrev Three (A : Type) := Bool → Bool → Bool → A

def sign (x : Bool) (z : A) : A := if x then -z else z

def pairGate (h : A → A) (f : Bool → Bool → A) (x y : Bool) : A :=
  h ((f false false + sign y (f false true)) +
    sign x (f true false + sign y (-(f true true))))

def onAB (h : A → A) (f : Three A) : Three A :=
  fun a b c => pairGate h (fun i j => f i j c) a b

def onBC (h : A → A) (f : Three A) : Three A :=
  fun a b c => pairGate h (fun i j => f a i j) b c

def tripleZ (f : Three A) : Three A :=
  fun a b c => sign a (sign b (sign c (f a b c)))

def twoFlips (f : Three A) : Three A :=
  fun a b c => sign c (f (!a) (!b) c)

def mark (f : Three A) : Three A :=
  fun a b c => sign b (f (!a) b c)

def opened (h : A → A) (f : Three A) : Three A := onBC h (onAB h f)

theorem firstPair (negNeg : ∀ x : A, -(-x) = x)
    (negAdd : ∀ x y : A, -(x+y) = -x + -y)
    (h : A → A) (odd : ∀ x, -(h x) = h (-x)) (f : Three A) :
    onAB h (tripleZ f) = twoFlips (onAB h f) := by
  funext a b c
  cases a <;> cases b <;> cases c <;>
    simp only [onAB, pairGate, tripleZ, twoFlips, sign, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, negNeg, negAdd, odd]

theorem secondPair (negNeg : ∀ x : A, -(-x) = x)
    (addComm : ∀ x y : A, x+y = y+x)
    (negAdd : ∀ x y : A, -(x+y) = -x + -y)
    (h : A → A) (odd : ∀ x, -(h x) = h (-x)) (f : Three A) :
    onBC h (twoFlips f) = mark (onBC h f) := by
  funext a b c
  cases b <;> cases c <;>
    simp only [onBC, pairGate, mark, twoFlips, sign, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, negNeg, negAdd, odd, addComm]

/-- W T = S W for V = (H ⊗ H) CZ, W = V_bc V_ab, T = Z_a Z_b Z_c
    and S = X_a Z_b. The third physical spin need not participate in the
    subsequent selector interaction. -/
theorem localMark (negNeg : ∀ x : A, -(-x) = x)
    (addComm : ∀ x y : A, x+y = y+x)
    (negAdd : ∀ x y : A, -(x+y) = -x + -y)
    (h : A → A) (odd : ∀ x, -(h x) = h (-x)) (f : Three A) :
    opened h (tripleZ f) = mark (opened h f) := by
  unfold opened
  rw [firstPair negNeg negAdd h odd, secondPair negNeg addComm negAdd h odd]

end Opening

/- Section 07 at the level of all Taylor coefficients. The two
   single-motion actions include the factor -i and their diagonal
   energies. D is the common no-jump loss, assumed exchange-equivariant.
   This operator proof needs neither commensurate spectra nor any
   numerical choices for the links or rates. -/
section Exchange

variable {A : Type} [Add A]

abbrev Motion (A : Type) := Fin 3 → A
abbrev Pair (A : Type) := Fin 3 → Fin 3 → A

def swap (x : Pair A) : Pair A := fun i j => x j i

/-- A common RR launch with the same unit input on each side. -/
def launch (unit zero : A) : Pair A :=
  fun i j => if i = 0 ∧ j = 0 then unit else zero

omit [Add A] in
theorem launchSymmetric (unit zero : A) :
    swap (launch unit zero) = launch unit zero := by
  funext i j
  simp only [launch, swap, and_comm]

/-- General loss pattern for the two, three and four outlet choices.
    The two same-level rows can mix HH with LL. Each unequal-level
    row uses the same function of its own and the exchanged component.
    For the single antisymmetric outlet this is a scaled difference. -/
def loss (zero : A) (hh ll mixed : A → A → A) (x : Pair A) : Pair A
  | 1, 1 => hh (x 1 1) (x 2 2)
  | 2, 2 => ll (x 1 1) (x 2 2)
  | 1, 2 => mixed (x 1 2) (x 2 1)
  | 2, 1 => mixed (x 2 1) (x 1 2)
  | _, _ => zero

omit [Add A] in
theorem symmetricLoss (zero : A) (hh ll mixed : A → A → A) (x : Pair A) :
    loss zero hh ll mixed (swap x) = swap (loss zero hh ll mixed x) := by
  funext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl

def generator (p m : Motion A → Motion A) (D : Pair A → Pair A)
    (x : Pair A) : Pair A :=
  fun i j => (p (fun r => x r j) i + m (x i) j) + D x i j

theorem exchange (addComm : ∀ x y : A, x+y = y+x)
    (p m : Motion A → Motion A) (D : Pair A → Pair A)
    (symmD : ∀ x, D (swap x) = swap (D x)) (x : Pair A) :
    generator m p D (swap x) = swap (generator p m D x) := by
  funext i j
  unfold generator
  rw [symmD, addComm (m _ _) (p _ _)]
  rfl

def power {B : Type} (G : B → B) (x : B) : Nat → B
  | 0 => x
  | n+1 => G (power G x n)

theorem allPowers (addComm : ∀ x y : A, x+y = y+x)
    (p m : Motion A → Motion A) (D : Pair A → Pair A)
    (symmD : ∀ x, D (swap x) = swap (D x))
    (x : Pair A) (ready : swap x = x) (n : Nat) :
    power (generator m p D) x n = swap (power (generator p m D) x n) := by
  induction n with
  | zero => exact ready.symm
  | succ n ih =>
    rw [power, power, ih]
    exact exchange addComm p m D symmD _

/- In the mixed HL, LH outlet, the minus-sector correction gives the
    same result as the plus sector for every power of the generator.
    Powers correspond to the unscaled coefficients of exp(tK). -/
omit [Zero R] in
theorem mixedPowers (negNeg : ∀ x : R, -(-x) = x)
    (addComm : ∀ x y : R, x + y = y + x)
    (negAdd : ∀ x y : R, -(x+y) = -x + -y)
    (sumComm : ∀ x y : A, x+y = y+x)
    (p m : Motion A → Motion A) (D : Pair A → Pair A)
    (symmD : ∀ x, D (swap x) = swap (D x))
    (x : Pair A) (ready : swap x = x) (n : Nat)
    (amp : A → Amplitude R) (anti : Bool) :
    let u := power (generator p m D) x n
    let v := power (generator m p D) x n
    correct anti true (row anti (amp (v 1 2)) (amp (v 2 1))) =
      row anti (amp (u 1 2)) (amp (u 2 1)) := by
  dsimp only
  rw [allPowers sumComm p m D symmD x ready n]
  exact swappedRow negNeg addComm negAdd anti true _ _

end Exchange

end Recursion.C30.Order

#print axioms Recursion.C30.Order.localMark
#print axioms Recursion.C30.Order.weyl
#print axioms Recursion.C30.Order.jointGate
#print axioms Recursion.C30.Order.mixedOutlet
#print axioms Recursion.C30.Order.symmetricLoss
#print axioms Recursion.C30.Order.allPowers
#print axioms Recursion.C30.Order.mixedPowers
