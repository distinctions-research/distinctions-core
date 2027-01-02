module
public import Spacetime.Triangles

/-!
# Gravity XIII. Mirror labels with fixed staggering

Input pairs are the two occupations, one pair per orbit of reversal
on an even line. The site parity stays fixed when the occupations swap.
This counts classical exact labels given the mirror action.
-/
@[expose] public section
namespace MirrorLabels

def sign (odd bit : Bool) : Fin 3 := if odd = bit then 1 else 2
def phase (odd : Bool) (x : Bool × Bool) : Fin 3 :=
  sign odd x.1 - sign odd x.2

theorem convention : ∀ odd x, phase odd x = sign odd x.1 + sign (!odd) x.2 ∧
    phase odd x = (if odd then 2 else 1 : Fin 3) *
      ((if x.1 then 1 else 0) - (if x.2 then 1 else 0)) := by decide

theorem wrong_sum :
    phase true (false,true) ≠ phase true (true,false) ∧
    sign true false - sign false true = sign true true - sign false false := by decide

def realize (odd : Bool) (c : Fin 3) : Bool × Bool :=
  if c = 0 then (false,false) else if c = 1 then (!odd,odd) else (odd,!odd)

theorem right : ∀ odd c, phase odd (realize odd c) = c := by decide

variable {I : Type} (odd : I → Bool)
def labels (x : I → Bool × Bool) (i : I) := phase (odd i) (x i)

theorem onto : Function.Surjective (labels odd) := by
  intro y
  exact ⟨fun i => realize (odd i) (y i), funext fun i => right (odd i) (y i)⟩

/-- An arbitrary memory decoding all single-link tests must have at
least this many states. Storing the labels themselves attains the bound. -/
theorem minimum [Fintype I] {M : Type} [Fintype M]
    (save : (I → Bool × Bool) → M) (read : M → I → Fin 3)
    (correct : ∀ x, read (save x) = labels odd x) :
    3 ^ Fintype.card I ≤ Fintype.card M := by
  classical
  have surj : Function.Surjective read := by
    intro y
    obtain ⟨x,h⟩ := onto odd y
    exact ⟨save x, (correct x).trans h⟩
  simpa using Fintype.card_le_of_surjective read surj

theorem size [Fintype I] [DecidableEq I] :
    Fintype.card (I → Fin 3) = 3 ^ Fintype.card I := by simp

end MirrorLabels
