module

public import Mathlib.Basic.Complex.Basic

/-!
# Marked packet test for a three-body crossing

C05, §§3–6. Input signs route one physically marked packet, followed by an
arbitrary reversible two-sign amplitude matrix. We only require the same
*zero pattern* of the two three-body amplitudes, weaker than equality up
to global phase. The endpoint tests isolate a single first sign without
assuming that different coherent paths are distinguishable.

In the convention used below, a matrix has input rows and output columns.
For a unitary matrix, its inverse is the conjugate transpose. The proof
only needs a two-sided inverse. It assumes a binary routing basis and does
not derive the basis, encounter geometry, or frequency of meetings.

`support_iff` gives the zero-pattern equivalence. `classification` then
determines every allowable projective factor and the corresponding
amplitudes. The test is for a single tagged packet.
-/

@[expose] public section
noncomputable section
namespace OrderTest

abbrev Gate := Bool → Bool → Bool → Bool → ℂ

def pairSum (f : Bool → Bool → ℂ) : ℂ :=
  (f false false + f false true) + (f true false + f true true)

def product (A B : Gate) (i j x y : Bool) : ℂ :=
  pairSum fun h u => A i j h u * B h u x y

def identityGate (i j x y : Bool) : ℂ :=
  if i = x ∧ j = y then 1 else 0

def Reversible (A : Gate) : Prop :=
  ∃ B : Gate, product A B = identityGate ∧ product B A = identityGate

inductive Holder where
  | left | middle | right
  deriving DecidableEq

open Holder

/-- Set e to true for passage on equal signs, false for passage on unlike signs. -/
def passes (e i j : Bool) : Bool := (i == j) == e

def route (e i j : Bool) (a b pos : Holder) : Holder :=
  if passes e i j then
    if pos = a then b else if pos = b then a else pos
  else pos

def holder (e i j k h u w : Bool) (t : Holder) : Holder :=
  route e u w middle right
    (route e h k left right (route e i j left middle t))

/-- Contact order 12, 13, 23. First sign output hu, second xw, third yz.
Triples of intermediate signs contribute coherently to the same readout. -/
def forward (e : Bool) (A : Gate) (i j k : Bool) (t : Holder)
    (x y z : Bool) (r : Holder) : ℂ :=
  let term := fun h => pairSum fun u w =>
    if holder e i j k h u w t = r then A i j h u * A h k x w * A u w y z else 0
  term false + term true

def reflect (A : Gate) : Gate := fun i j x y => A j i y x

def mirror : Holder → Holder
  | left => right
  | middle => middle
  | right => left

/-- Reflection gives order 23, 13, 12, reversing the two ports at each collision. -/
def backward (e : Bool) (A : Gate) (i j k : Bool) (t : Holder)
    (x y z : Bool) (r : Holder) : ℂ :=
  forward e (reflect A) k j i (mirror t) z y x (mirror r)

def Consistent (e : Bool) (A : Gate) : Prop :=
  ∀ i j k t x y z r, forward e A i j k t x y z r = 0 ↔ backward e A i j k t x y z r = 0

variable {e : Bool} {A B : Gate}

private theorem reflect_consistent (hc : Consistent e A) : Consistent e (reflect A) := by
  intro i j k t x y z r
  have h := (hc k j i (mirror t) z y x (mirror r)).symm
  cases t <;> cases r <;> exact h

private theorem reflect_inverse (h : product A B = identityGate) :
    product (reflect A) (reflect B) = identityGate := by
  funext i j x y
  have h' := congrFun (congrFun (congrFun (congrFun h j) i) y) x
  simp only [product, pairSum, reflect, identityGate] at h' ⊢
  simp only [and_comm (a := i = x) (b := j = y), ← h']
  ac_rfl

private theorem nonempty_rows (h : product A B = identityGate) :
    ∀ i j, A i j false false ≠ 0 ∨ A i j false true ≠ 0 ∨
      A i j true false ≠ 0 ∨ A i j true true ≠ 0 := by
  intro i j
  have h' := congrFun (congrFun (congrFun (congrFun h i) j) i) j
  by_contra! hall
  simp [identityGate, product, pairSum, hall] at h'

private theorem nonempty_cols (h : product B A = identityGate) :
    ∀ i j, A false false i j ≠ 0 ∨ A false true i j ≠ 0 ∨
      A true false i j ≠ 0 ∨ A true true i j ≠ 0 := by
  intro i j
  have h' := congrFun (congrFun (congrFun (congrFun h i) j) i) j
  by_contra! hall
  simp [identityGate, product, pairSum, hall] at h'

/-- Remove the last collision from an identically zero amplitude. -/
private theorem cancel (h : product A B = identityGate)
    (f : Bool → Bool → ℂ) (hh : ∀ y z, pairSum (fun u w => f u w * A u w y z) = 0)
    (u w : Bool) : f u w = 0 := by
  have aux : pairSum (fun y z => pairSum (fun p q => f p q * A p q y z) * B y z u w)
      = pairSum (fun p q => f p q * product A B p q u w) := by
    unfold product pairSum
    ring
  simp only [h, hh, zero_mul] at aux
  cases u <;> cases w <;> simp [pairSum, identityGate] at aux <;> exact aux.symm

/-- The third packet, routed away immediately in reverse order, cannot
return. In forward order it can stay on 3 through 13 for only one h. -/
theorem forbidden_return (hc : Consistent e A) (inv : product A B = identityGate) :
    ∀ i j u x, A i j (!j) u = 0 ∨ A (!j) (if e then j else !j) x
      (if e then !u else u) = 0 := by
  intro i j u x
  let k := if e then j else !j
  let f := fun p q => if passes e p q then (0 : ℂ) else A i j (!j) p * A (!j) k x q
  have hz : ∀ y z, pairSum (fun p q => f p q * A p q y z) = 0 := by
    intro y z
    have t := hc i j k right x y z right
    cases e <;> cases j <;>
      simp [f, k, backward, forward, mirror, pairSum, holder, route, passes] at t ⊢ <;>
      exact t
  have h := cancel inv f hz u (if e then !u else u)
  cases e <;> cases u <;> simpa [f, k, passes] using h

private theorem two_terms {a b : ℂ} (h : a + b = 0) : a = 0 ↔ b = 0 := by
  constructor <;> intro hz <;> simpa [hz] using h

private theorem four_terms {a b c d : ℂ} (h : a + b = 0 ↔ c + d = 0) :
    (a = 0 → b = 0 → (c = 0 ↔ d = 0)) ∧ (c = 0 → d = 0 → (a = 0 ↔ b = 0)) :=
  ⟨fun ha hb => two_terms (h.mp (by rw [ha, hb, add_zero])),
   fun hc hd => two_terms (h.mpr (by rw [hc, hd, add_zero]))⟩

/-- Signs either stay fixed or both flip. -/
def output (e i : Bool) := if e then i else !i

def SignLaw (e : Bool) (A : Gate) : Prop :=
  ∀ i j x y, A i j x y ≠ 0 ↔ x = output e i ∧ y = output e j

/- After the forbidden returns, a handful of sparse readouts suffice.
Each s below compares a specified input (three signs and marked holder)
with one specified output. The sums contain two terms in total, except
s5 which has two on either side. A lone nonzero term cannot cancel.
Only propositional reasoning on the sixteen zero tests remains. -/
set_option maxHeartbeats 3000000 in
theorem unlike_necessary (hr : Reversible A) (hc : Consistent false A) : SignLaw false A := by
  obtain ⟨B, h, h'⟩ := hr
  have rows := nonempty_rows h
  have cols := nonempty_cols h'
  have l := forbidden_return hc h
  have r := forbidden_return (reflect_consistent hc) (reflect_inverse h)
  simp [Bool.forall_bool, reflect, SignLaw, output] at l r rows cols ⊢
  have s1 := hc false false true middle false false true left
  have s2 := hc true false false middle true false false right
  have s3 := hc false true true middle false false true right
  have s4 := hc true true false middle true false false left
  have s5 := hc true false false right false false true middle
  have s6 := hc false true true middle false true true right
  have s7 := hc true true false middle true true false left
  have s8 := hc true false false middle true true false right
  simp [forward, backward, reflect, pairSum, mirror, holder, route, passes]
    at s1 s2 s3 s4 s5 s6 s7 s8
  clear h h' hc
  have t1 := two_terms s1
  have t2 := two_terms s2
  have t3 := two_terms s3
  have t4 := two_terms s4
  have t5 := four_terms s5
  have t6 := two_terms s6
  have t7 := two_terms s7
  have t8 := two_terms s8
  clear s1 s2 s3 s4 s5 s6 s7 s8
  simp only [mul_eq_zero] at t1 t2 t3 t4 t5 t6 t7 t8
  grind (branches := 20000) only

set_option maxHeartbeats 3000000 in
theorem equal_necessary (hr : Reversible A) (hc : Consistent true A) : SignLaw true A := by
  obtain ⟨B, h, h'⟩ := hr
  have rows := nonempty_rows h
  have cols := nonempty_cols h'
  have l := forbidden_return hc h
  have r := forbidden_return (reflect_consistent hc) (reflect_inverse h)
  simp [Bool.forall_bool, reflect, SignLaw, output] at l r rows cols ⊢
  have s1 := hc true true false middle false true false right
  have s2 := hc false true true middle false true false left
  have s3 := hc true false false middle true false true left
  have s4 := hc false false true middle true false true right
  have s5 := hc true true false right false true true middle
  have s6 := hc false true true middle false false true left
  have s7 := hc true true false middle true false false right
  have s8 := hc false false true middle true false false right
  have s9 := hc true true false middle false true true right
  have s10 := hc true false false middle true false false left
  simp [forward, backward, reflect, pairSum, mirror, holder, route, passes]
    at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  clear h h' hc
  have t1 := two_terms s1
  have t2 := two_terms s2
  have t3 := two_terms s3
  have t4 := two_terms s4
  have t5 := four_terms s5
  have t6 := two_terms s6
  have t7 := two_terms s7
  have t8 := two_terms s8
  have t9 := two_terms s9
  have t10 := two_terms s10
  clear s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  simp only [mul_eq_zero] at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  grind (branches := 20000) only

abbrev Weight := Bool → Bool → ℂ

def monomial (e : Bool) (c : Weight) : Gate := fun i j x y =>
  if x = output e i ∧ y = output e j then c i j else 0

theorem signLaw_iff :
    SignLaw e A ↔ ∃ c : Weight, A = monomial e c ∧ ∀ i j, c i j ≠ 0 := by
  constructor
  · intro h
    refine ⟨fun i j => A i j (output e i) (output e j), ?_,
      fun i j => (h i j _ _).mpr ⟨rfl, rfl⟩⟩
    funext i j x y
    unfold monomial
    split
    · next this => obtain ⟨rfl, rfl⟩ := this; rfl
    · next this => exact not_ne_iff.mp (mt (h i j x y).mp this)
  · rintro ⟨c, rfl, hc⟩ i j x y
    simp [monomial, hc]

theorem monomial_reversible (e : Bool) {c : Weight} (hc : ∀ i j, c i j ≠ 0) :
    Reversible (monomial e c) := by
  refine ⟨monomial e (fun i j => (c (output e i) (output e j))⁻¹), ?_, ?_⟩ <;>
    funext i j x y <;> cases e <;> cases i <;> cases j <;>
    simp [product, monomial, output, identityGate, pairSum, hc, mul_ite, eq_comm]

def finalHolder (e i j k : Bool) (t : Holder) : Holder :=
  holder e i j k (output e i) (output e j) (output e k) t

theorem final_reflect (e i j k : Bool) (t : Holder) :
    finalHolder e k j i (mirror t) = mirror (finalHolder e i j k t) := by
  cases e <;> cases i <;> cases j <;> cases k <;> cases t <;> rfl

def forwardWeight (e : Bool) (c : Weight) (i j k : Bool) : ℂ :=
  c i j * c (output e i) k * c (output e j) (output e k)

def backwardWeight (e : Bool) (c : Weight) (i j k : Bool) : ℂ :=
  c j k * c i (output e k) * c (output e i) (output e j)

theorem forward_monomial (e : Bool) (c : Weight) (i j k : Bool) (t : Holder)
    (x y z : Bool) (r : Holder) :
    forward e (monomial e c) i j k t x y z r =
      if finalHolder e i j k t = r ∧ x = i ∧ y = j ∧ z = k then forwardWeight e c i j k else 0 := by
  cases e <;> cases i <;> cases j <;> cases k <;>
    simp [finalHolder, forward, pairSum, monomial, output, forwardWeight,
      mul_ite, ite_mul, ← ite_and, and_comm, and_assoc]

private theorem mirror_eq (t r : Holder) : mirror t = mirror r ↔ t = r := by
  cases t <;> cases r <;> decide

theorem backward_monomial (e : Bool) (c : Weight) (i j k : Bool) (t : Holder)
    (x y z : Bool) (r : Holder) :
    backward e (monomial e c) i j k t x y z r =
      if finalHolder e i j k t = r ∧ x = i ∧ y = j ∧ z = k then backwardWeight e c i j k else 0 := by
  have h : reflect (monomial e c) = monomial e (fun i j => c j i) := by
    funext i j x y
    simp [reflect, monomial, and_comm]
  simp [backward, h, forward_monomial, forwardWeight, backwardWeight, final_reflect,
    mirror_eq, and_comm, and_assoc]

/-- An exact classification using only which readouts have zero amplitude. -/
theorem support_iff (e : Bool) (A : Gate) :
    Reversible A ∧ Consistent e A ↔ SignLaw e A := by
  constructor
  · rintro ⟨hr, hc⟩
    cases e
    · exact unlike_necessary hr hc
    · exact equal_necessary hr hc
  · intro hs
    obtain ⟨c, rfl, hc⟩ := signLaw_iff.mp hs
    refine ⟨monomial_reversible e hc, ?_⟩
    intro i j k t x y z r
    rw [forward_monomial, backward_monomial]
    split <;> simp [forwardWeight, backwardWeight, hc]

/-- A single comparison factor for all inputs and outputs. -/
def Agrees (e : Bool) (A : Gate) (p : ℂ) : Prop :=
  ∀ i j k t x y z r, forward e A i j k t x y z r = p * backward e A i j k t x y z r

variable {p : ℂ} {c : Weight}

theorem agrees_monomial_iff : Agrees e (monomial e c) p ↔
    ∀ i j k, forwardWeight e c i j k = p * backwardWeight e c i j k := by
  constructor
  · intro h i j k
    simpa [forward_monomial, backward_monomial] using
      h i j k left i j k (finalHolder e i j k left)
  · intro h i j k t x y z r
    rw [forward_monomial, backward_monomial]
    split
    · exact h i j k
    · simp

/-- Equal passage requires exact equality. For unlike passage the
two ordered success amplitudes are equal or opposite, respectively. -/
def Compatible (e : Bool) (c : Weight) (p : ℂ) : Prop :=
  (p = 1 ∧ (e = true ∨ c true false = c false true)) ∨
  (p = -1 ∧ e = false ∧ c true false = -c false true)

theorem phases_iff (hc : ∀ i j, c i j ≠ 0) :
    Agrees e (monomial e c) p ↔ Compatible e c p := by
  rw [agrees_monomial_iff]
  constructor
  · intro h
    cases e
    · have h0 := h false false false
      have h1 := h true true true
      simp [forwardWeight, backwardWeight, output] at h0 h1
      have swap : c true false = p * c false true := by
        apply mul_left_cancel₀ (hc false false)
        apply mul_right_cancel₀ (hc true true)
        rw [h0]
        ring
      have back : c false true = p * c true false := by
        apply mul_left_cancel₀ (hc true true)
        apply mul_right_cancel₀ (hc false false)
        rw [h1]
        ring
      have sq : p ^ 2 = 1 := by
        apply mul_right_cancel₀ (hc false true)
        rw [sq, mul_assoc, ← swap, ← back, one_mul]
      rcases sq_eq_one_iff.mp sq with hp | hp
      · exact .inl ⟨hp, .inr (by simpa [hp] using swap)⟩
      · exact .inr ⟨hp, rfl, by simpa [hp] using swap⟩
    · have hh := h false false false
      let a := c false false
      have hn : a * a * a ≠ 0 := mul_ne_zero (mul_ne_zero (hc _ _) (hc _ _)) (hc _ _)
      refine .inl ⟨mul_right_cancel₀ hn ?_, .inl rfl⟩
      rw [one_mul]
      exact hh.symm
  · intro h i j k
    rcases h with ⟨rfl, he | hw⟩ | ⟨rfl, rfl, hw⟩
    · subst e
      simp only [forwardWeight, backwardWeight, output, ite_true]
      ring
    · cases e <;> cases i <;> cases j <;> cases k <;>
        simp [forwardWeight, backwardWeight, output, hw] <;> ring
    · cases i <;> cases j <;> cases k <;>
        simp [forwardWeight, backwardWeight, output, hw] <;> ring

/-- C05 local dichotomy, strengthened to include exactly which global
factors and complex amplitudes work, with no monomial assumption. -/
theorem classification (e : Bool) (A : Gate) {p : ℂ} (hp : p ≠ 0) :
    Reversible A ∧ Agrees e A p ↔
      ∃ c : Weight, A = monomial e c ∧ (∀ i j, c i j ≠ 0) ∧ Compatible e c p := by
  constructor
  · rintro ⟨hr, ha⟩
    have hs : Consistent e A := by
      intro i j k t x y z r
      rw [ha]
      simp [hp]
    obtain ⟨c, rfl, hc⟩ := signLaw_iff.mp ((support_iff e A).mp ⟨hr, hs⟩)
    exact ⟨c, rfl, hc, (phases_iff hc).mp ha⟩
  · rintro ⟨c, rfl, hc, hw⟩
    exact ⟨monomial_reversible e hc, (phases_iff hc).mpr hw⟩

open scoped ComplexConjugate

def adjoint (A : Gate) : Gate := fun i j x y => conj (A x y i j)

def Unitary (A : Gate) : Prop :=
  product A (adjoint A) = identityGate ∧ product (adjoint A) A = identityGate

theorem unitary_monomial_iff :
    Unitary (monomial e c) ↔ ∀ i j, Complex.normSq (c i j) = 1 := by
  constructor
  · intro h i j
    have hii := congrFun (congrFun (congrFun (congrFun h.1 i) j) i) j
    cases e <;> cases i <;> cases j <;>
      simpa [product, pairSum, adjoint, identityGate, monomial, output, Complex.mul_conj] using hii
  · intro h
    constructor <;> funext i j x y <;> cases x <;> cases y <;>
      cases e <;> cases i <;> cases j <;>
      simp [product, pairSum, adjoint, identityGate, monomial, output,
        Complex.mul_conj, ← Complex.normSq_eq_conj_mul_self, h]

/-- The marked-packet test for an arbitrary two-sign unitary after routing. -/
theorem unitary_classification (e : Bool) (A : Gate) {p : ℂ} (hp : p ≠ 0) :
    Unitary A ∧ Agrees e A p ↔
      ∃ c : Weight, A = monomial e c ∧
        (∀ i j, Complex.normSq (c i j) = 1) ∧ Compatible e c p := by
  constructor
  · rintro ⟨hu, ha⟩
    obtain ⟨c, rfl, _, hw⟩ :=
      (classification e A hp).mp ⟨⟨adjoint A, hu⟩, ha⟩
    exact ⟨c, rfl, unitary_monomial_iff.mp hu, hw⟩
  · rintro ⟨c, rfl, hn, hw⟩
    have hc : ∀ i j, c i j ≠ 0 := by
      intro i j hz
      have h := hn i j
      simp [hz] at h
    exact ⟨unitary_monomial_iff.mpr hn, (phases_iff hc).mpr hw⟩

theorem real_witness (e : Bool) :
    Unitary (monomial e (fun _ _ => 1)) ∧ Agrees e (monomial e (fun _ _ => 1)) 1 :=
  (unitary_classification _ _ one_ne_zero).mpr
    ⟨_, rfl, fun _ _ => Complex.normSq_one, .inl ⟨rfl, .inr rfl⟩⟩

/-- Negating just the 10 amplitude realizes a genuine minus sign between
the two triple resolutions. -/
theorem minus_witness :
    ∃ A : Gate, Unitary A ∧ Agrees false A (-1) ∧ ¬ Agrees false A 1 := by
  let c : Weight := fun i j => if i = true ∧ j = false then -1 else 1
  have hn : ∀ i j, c i j ≠ 0 := by intro i j; unfold c; split <;> simp
  have hu : Unitary (monomial false c) := by
    apply unitary_monomial_iff.mpr
    intro i j
    unfold c
    split <;> simp
  refine ⟨monomial false c, hu,
    (phases_iff hn).mpr (.inr ⟨rfl, rfl, rfl⟩), ?_⟩
  rw [phases_iff hn]
  have hneg : (-1 : ℂ) ≠ 1 := by
    intro h
    have hn : (2 : ℕ) ≠ 0 := by decide
    apply hn
    apply CharZero.cast_injective (R := ℂ)
    rw [Nat.cast_zero, Nat.cast_succ, Nat.cast_one]
    exact (congrArg ((1:ℂ) + ·) h.symm).trans (add_neg_cancel _)
  simp [Compatible, c, hneg, Ne.symm hneg]

end OrderTest
