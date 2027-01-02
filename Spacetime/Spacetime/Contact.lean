module

public import Std

@[expose] public section

/-!
# Four-letter contact

Words use indices 0,1,2,3 for names 1,2,3,4. The state of a register is a
function from words to amplitudes. Every operator equality below is pointwise
on the original words, including the words outside the selected subspace.
The signed calculations use unnormalized integer columns. The final section
extends the identities to arbitrary commutative-ring amplitudes. The doubled
swap itself allows any amplitude type with zero.
No clock, propagator or continuum statement enters this file.
-/

namespace Contact

abbrev C := Fin 4
abbrev Word := C × C × C

private theorem allWords {P : Word → Prop} (h : ∀ x y z : C, P (x,y,z)) :
    ∀ t : Word, P t := by
  rintro ⟨x,y,z⟩
  exact h x y z

/-- The symmetric three-letter collision. -/
def F (t : Word) : Word :=
  let (x,y,z) := t
  if x = y then (z,z,x)
  else if x = z then (y,x,y)
  else if y = z then (y,x,x)
  else (x,y,z)

theorem involution : ∀ t : Word, F (F t) = t := by apply allWords; decide

/-- Permutation action on amplitudes. The inverse is F itself. -/
def act {R : Type} (ψ : Word → R) (t : Word) := ψ (F t)

/-- An arbitrary joint state of a single and a double register. -/
def doubled {R : Type} [Zero R] (ψ : C → C → R) (t : Word) : R :=
  if t.2.1 = t.2.2 then ψ t.1 t.2.1 else 0

theorem doubleSupport : ∀ t : Word, (F t).2.1 = (F t).2.2 ↔ t.2.1 = t.2.2 := by
  apply allWords
  decide

theorem doubleWord : ∀ x y : C, F (x,y,y) = (y,x,x) := by decide

/-- The input may be entangled, with no w,d restriction. -/
theorem doubledSwap {R : Type} [Zero R] (ψ : C → C → R) (t : Word) :
    act (doubled ψ) t = doubled (fun x y => ψ y x) t := by
  unfold act doubled
  by_cases h : t.2.1 = t.2.2
  · obtain ⟨x,y,z⟩ := t
    change y = z at h
    subst z
    simp [doubleWord]
  · simp only [doubleSupport t, h, ite_false]

inductive Group where
  | left
  | right
  deriving DecidableEq, Repr

def sigma : Group → Int
  | .left => 1
  | .right => -1

def base : Group → C
  | .left => 0
  | .right => 2

/-- P+ when neg=false, P− when neg=true. The third site is ignored. -/
def P (p : Group) (neg : Bool) (t : Word) : Int :=
  let x := base p
  let y := x+1
  if t.1 = x ∧ t.2.1 = y then 1
  else if t.1 = y ∧ t.2.1 = x then (if neg then -1 else 1)
  else 0

/-- The w column is constant 1, the d column has these signs. -/
def d (t : Word) : Int := if t.2.2 < 2 then 1 else -1

theorem dSquared : ∀ t : Word, d t * d t = 1 := by apply allWords; decide

private theorem positiveColumns (p : Group) :
    ∀ t : Word, P p false (F t) = P p false t ∧
      P p false (F t) * d (F t) = P p false t * d t := by
  cases p <;> apply allWords <;> decide

private theorem negativeColumns (p : Group) :
    ∀ t : Word, P p true (F t) = -sigma p * (P p true t * d t) ∧
      P p true (F t) * d (F t) = -sigma p * P p true t := by
  cases p <;> apply allWords <;> decide

/-- An arbitrary superposition of the four product columns in the order
P+ w, P+ d, P− w, P− d. -/
def encode (p : Group) (u v x y : Int) (t : Word) : Int :=
  u * P p false t + v * (P p false t * d t) +
  x * P p true t  + y * (P p true t  * d t)

def cost (ψ : Word → Int) (t : Word) := ψ t - act ψ t

/-- On the positive sector I−F vanishes. On the negative sector it is
I+σ X, with X exchanging the w,d coordinates. No leakage outside the code. -/
theorem contact (p : Group) (u v x y : Int) (t : Word) :
    cost (encode p u v x y) t =
      encode p 0 0 (x + sigma p * y) (y + sigma p * x) t := by
  unfold cost act encode
  obtain ⟨h₁,h₂⟩ := positiveColumns p t
  obtain ⟨h₃,h₄⟩ := negativeColumns p t
  rw [h₂,h₄,h₁,h₃]
  grind

theorem dark (p : Group) (u v : Int) (t : Word) :
    cost (encode p u v 0 0) t = 0 := by
  rw [contact]
  simp [encode]

/-- The diagonal orientation contrast of the pair flips its signed basis. -/
theorem flip (p : Group) (u v x y : Int) (t : Word) :
    P p true t * encode p u v x y t = encode p x y u v t := by
  have h : ∀ t : Word, P p true t * P p false t = P p true t ∧
      P p true t * P p true t = P p false t := by
    cases p <;> apply allWords <;> decide
  obtain ⟨h₁,h₂⟩ := h t
  unfold encode
  grind

/-- In the program's active sector the two eigenvectors have costs zero and two.
This also distinguishes the orientation-dependent dark direction from P+. -/
theorem activeZero (p : Group) (x : Int) (t : Word) :
    cost (encode p 0 0 x (-sigma p * x)) t = 0 := by
  rw [contact]
  cases p <;> simp only [sigma, encode] <;> grind

theorem activeTwo (p : Group) (x : Int) (t : Word) :
    cost (encode p 0 0 x (sigma p * x)) t = 2 * encode p 0 0 x (sigma p * x) t := by
  rw [contact]
  cases p <;> simp only [sigma, encode] <;> grind

/-! Two complementary unequal pairs touching the *same* physical letter.
We keep all five letters in the state function. The two contributions are
added as generators, with no claim about a sequential gate product. -/

abbrev Pair := C × C
abbrev Shared := Pair × Pair × C

def left (s : Shared) : Word := (s.1.1,s.1.2,s.2.2)
def right (s : Shared) : Word := (s.2.1.1,s.2.1.2,s.2.2)

def touchLeft (s : Shared) : Shared :=
  let (x,y,z) := F (left s)
  ((x,y),s.2.1,z)

def touchRight (s : Shared) : Shared :=
  let (x,y,z) := F (right s)
  (s.1,(x,y),z)

/-- k and l are the two program signs. -/
def joint (k l : Bool) (x y : Int) (s : Shared) : Int :=
  P .left k (left s) * P .right l (right s) * (x + y*d (left s))

private theorem fromLeft (l : Bool) (x y : Int) (s : Shared) :
    joint true l x y s = P .right l (right s) * encode .left 0 0 x y (left s) := by
  unfold joint encode
  grind

private theorem fromRight (k : Bool) (x y : Int) (s : Shared) :
    joint k true x y s = P .left k (left s) * encode .right 0 0 x y (right s) := by
  unfold joint encode
  rw [show d (left s) = d (right s) by rfl]
  grind

theorem sharedLeft (l : Bool) (x y : Int) (s : Shared) :
    joint true l x y s - joint true l x y (touchLeft s) =
      joint true l (x+y) (y+x) s := by
  rw [fromLeft, fromLeft, fromLeft]
  have h := contact .left 0 0 x y (left s)
  simp only [sigma, Int.one_mul] at h
  rw [← h]
  unfold cost act
  rw [Int.mul_sub]
  rfl

theorem sharedRight (k : Bool) (x y : Int) (s : Shared) :
    joint k true x y s - joint k true x y (touchRight s) =
      joint k true (x-y) (y-x) s := by
  rw [fromRight, fromRight, fromRight]
  have h := contact .right 0 0 x y (right s)
  simp only [sigma, Int.neg_mul, Int.one_mul, ← Int.sub_eq_add_neg] at h
  rw [← h]
  unfold cost act
  rw [Int.mul_sub]
  rfl

/-- Both active. The scalar 2 survives, with exactly zero net flip. -/
theorem colocated (x y : Int) (s : Shared) :
    (joint true true x y s - joint true true x y (touchLeft s)) +
    (joint true true x y s - joint true true x y (touchRight s)) =
    2 * joint true true x y s := by
  rw [sharedLeft, sharedRight]
  unfold joint
  grind

/-! Extension of the checked integer columns to arbitrary scalar amplitudes.
The four inputs can be chosen independently at each spectator index. -/
section Scalar

variable {R : Type} [Lean.Grind.CommRing R]
local instance : IntCast R := Lean.Grind.Ring.intCast

def expansion (p : Group) (u v x y : R) (t : Word) : R :=
  u * Int.cast (P p false t) + v * Int.cast (P p false t * d t) +
  x * Int.cast (P p true t) + y * Int.cast (P p true t * d t)

theorem arbitraryAmplitudes (p : Group) (u v x y : R) (t : Word) :
    expansion p u v x y t - expansion p u v x y (F t) =
      expansion p 0 0 (x + Int.cast (sigma p) * y) (y + Int.cast (sigma p) * x) t := by
  unfold expansion
  obtain ⟨h₁,h₂⟩ := positiveColumns p t
  obtain ⟨h₃,h₄⟩ := negativeColumns p t
  rw [h₂,h₄,h₁,h₃]
  simp only [Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_neg]
  grind

def coherentJoint (x y : R) (s : Shared) : R :=
  x * Int.cast (joint true true 1 0 s) + y * Int.cast (joint true true 0 1 s)

theorem colocatedAmplitudes (x y : R) (s : Shared) :
    (coherentJoint x y s - coherentJoint x y (touchLeft s)) +
    (coherentJoint x y s - coherentJoint x y (touchRight s)) =
    2 * coherentJoint x y s := by
  have h₁ := congrArg (fun n : Int => (Int.cast n : R)) (colocated 1 0 s)
  have h₂ := congrArg (fun n : Int => (Int.cast n : R)) (colocated 0 1 s)
  simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_sub,
    Lean.Grind.Ring.intCast_mul] at h₁ h₂
  unfold coherentJoint
  grind

/-- One d excitation in a two-register w background. The first register
is physically single and the second uses the equal-letter encoding. -/
def oneTag (x y : R) (i j : C) : R :=
  x * Int.cast (d (i,i,i)) + y * Int.cast (d (j,j,j))

/-- The ungated bond cost is the two-vertex Laplacian on the one-tag sector. -/
theorem oneTagBond (x y : R) (t : Word) :
    doubled (oneTag x y) t - act (doubled (oneTag x y)) t =
      doubled (oneTag (x-y) (y-x)) t := by
  rw [doubledSwap]
  unfold doubled oneTag
  split <;> grind

end Scalar

#print axioms oneTagBond
#print axioms colocatedAmplitudes


#print axioms arbitraryAmplitudes
#print axioms involution
#print axioms doubledSwap
#print axioms contact
#print axioms dark
#print axioms flip
#print axioms activeZero
#print axioms activeTwo
#print axioms colocated

end Contact
