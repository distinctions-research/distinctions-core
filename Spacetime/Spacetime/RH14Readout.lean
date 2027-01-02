module

public import Std

@[expose] public section

/-!
The 154 leaf's three branches use chronological words in ordinary swaps.
The phase statements concern characters of the cyclic group of order three.
No timing, energy, normalization or choice of physical phases is inferred.
-/
namespace ReturnHome.Readout
open Lean.Grind

abbrev Triple (A : Type) := A × A × A
abbrev D := Fin 3
variable {A : Type}

def BA : Triple A → Triple A | (a,b,c) => (b,a,c)
def BC : Triple A → Triple A | (a,b,c) => (a,c,b)
def R : Triple A → Triple A | (a,b,c) => (c,a,b)
def left : Triple A → Triple A | (a,b,c) => (b,c,a)

/-- Labels 0,1,2 correspond to BA BA, BC BA, BA BC in temporal order. -/
def branch (l : D) (v : Triple A) : Triple A :=
  if l=0 then BA (BA v) else if l=1 then BA (BC v) else BC (BA v)

theorem routes (v : Triple A) :
    branch 0 v = v ∧ branch 1 v = R v ∧ branch 2 v = left v ∧
    R (left v) = v ∧ left (R v) = v ∧ R (R v) = left v := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem route_reflection (l : D) (v : Triple A) :
    BA (branch l v) = branch (-l) (BA v) := by
  rcases (show ∀ j : D, j=0 ∨ j=1 ∨ j=2 by decide) l with rfl|rfl|rfl <;> rfl

def expn (l s t : D) : D := l*(s+t)

theorem classifies : ∀ s t : D, s ≠ 0 → t ≠ 0 →
    ((s+t=0 ↔ s = -t) ∧ (s+t ≠ 0 ↔ s=t) ∧ (s=t → s+t = -s)) := by decide

theorem covariance : ∀ l s t : D,
    expn l s t = expn l t s ∧ expn l s t = l*s+l*t ∧
    expn l (-s) (-t) = -(expn l s t) ∧ expn (-l) (-s) (-t) = expn l s t := by decide

theorem readout : ∀ l u s t : D,
    l-u+u=l ∧ l+u-u=l ∧ -(l-u)=(-l)-(-u) ∧
    expn l s t = expn (l-u) s t + expn u s t ∧
    expn (l+u) s t = expn l s t + expn u s t := by decide

def shift (q : D × D) : D × D := (q.1-q.2,q.2)
def restore (q : D × D) : D × D := (q.1+q.2,q.2)

theorem reversible : ∀ q : D × D, restore (shift q) = q ∧ shift (restore q) = q := by
  simp only [Prod.forall]
  decide

variable {K : Type} [CommRing K]

/-- A primitive order-three character. The sum relation distinguishes it
from the trivial character over the complex numbers. -/
structure Primitive (χ : D → K) : Prop where
  zero : χ 0 = 1
  add : ∀ m n, χ (m+n) = χ m * χ n
  total : χ 0 + χ 1 + χ 2 = 0

variable {χ : D → K}

theorem two_species (h : Primitive χ) (l s t : D) :
    χ (expn l s t) = χ (l*s) * χ (l*t) := by
  rw [(covariance l s t).2.1, h.add]

/-- At output label l the unique input label was l+u. The same exponent
has been used on the independent job amplitudes f without changing χ. -/
theorem kickback (h : Primitive χ) (s t : D) (f : D → K) (l u : D) :
    χ (expn (l+u) s t) * f u =
      χ (expn l s t) * (χ (expn u s t) * f u) := by
  rw [(readout l u s t).2.2.2.2, h.add]
  grind

theorem uniform (h : Primitive χ) (s t : D) (ho : s = -t) (l : D) :
    χ (expn l s t) = 1 := by
  rw [ho, (show ∀ i j : D, expn i (-j) j = 0 by decide) l t, h.zero]

theorem zero_sum (h : Primitive χ) (s t : D) (hs : s ≠ 0) (ht : t ≠ 0) (he : s=t) :
    χ (expn 0 s t) + χ (expn 1 s t) + χ (expn 2 s t) = 0 := by
  have nz := (classifies s t hs ht).2.1.mpr he
  have pair : ∀ i j : D, i+j ≠ 0 →
      expn 0 i j = 0 ∧ ((expn 1 i j = 1 ∧ expn 2 i j = 2) ∨
                       (expn 1 i j = 2 ∧ expn 2 i j = 1)) := by decide
  obtain ⟨h0,⟨h1,h2⟩|⟨h1,h2⟩⟩ := pair s t nz
  · rw [h0,h1,h2,h.total]
  · rw [h0,h1,h2]
    have hsum := h.total
    grind

#print axioms routes
#print axioms route_reflection
#print axioms classifies
#print axioms covariance
#print axioms readout
#print axioms reversible
#print axioms two_species
#print axioms kickback
#print axioms uniform
#print axioms zero_sum
end ReturnHome.Readout
