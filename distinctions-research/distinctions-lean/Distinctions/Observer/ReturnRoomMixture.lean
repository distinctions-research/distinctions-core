module

public import Distinctions.Observer.ReturnRoomErrors
public import Distinctions.Observer.ReturnRoomMailbox

@[expose] public section

/-!
# What is lost when only one word returns

The two half-visits expose counts c₁, c₂. With the fixed correction,
the residual exponents are c₁−1, c₂−1. On the joint sector code
one of these is zero and the other is a signed quarter turn. Averaging
over the missing fair word gives the three diagonal error terms used
in the decoder bound.
-/

noncomputable section
namespace Distinctions.Observer.ReturnRoom.Errors
open scoped ComplexConjugate
open Complex

def axis (w : Letter) := w.1 != w.2
def sign (w : Letter) : ℤ := if w.1 then 1 else -1

theorem corrected (w : Letter) :
    (((Mask.counts w).1 : ℤ) - 1, ((Mask.counts w).2 : ℤ) - 1) =
      if axis w then (0, sign w) else (sign w, 0) := by
  obtain ⟨a,b⟩ := w
  cases a <;> cases b <;> decide

/-- Normalized diagonal coefficient for this pair of missing bits. -/
def residual (w x : Letter) : ℂ :=
  let affected := if axis w then x.2 else x.1
  (if affected then (if w.1 then I else -I) else 1) / 2

def q (u x : Bool) : ℂ :=
  (if x then (if u then I else -I) else 1) / 2

def z (x : Bool) : ℂ := if x then -(1/2) else 1/2

theorem avg (a b : Bool) :
    q true a * conj (q true b) + q false a * conj (q false b) =
      (1/2 : ℂ) * conj (1/2 : ℂ) + z a * conj (z b) := by
  have two : conj (2 : ℂ) = 2 := by rw [show (2 : ℂ) = 1 + 1 from one_add_one_eq_two.symm, map_add, map_one]
  cases a <;> cases b <;> simp [q, z, two] <;> ring_nf
  simp [I_sq]
  ring

/-- Equality on every matrix unit, including off-diagonal entries. -/
theorem mixture (x y : Letter) :
    (∑ w, residual w x * conj (residual w y)) / 4 =
      ∑ s, (weight s : ℂ) * (entry s x * conj (entry s y)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [Fintype.sum_bool]
  let term (i a b : Bool) := q i a * conj (q i b)
  let t := (1/2 : ℂ) * conj (1/2 : ℂ)
  change ((term true x.1 y.1 + term true x.2 y.2) + (term false x.2 y.2 + term false x.1 y.1))/4 =
    (((1/2 : ℝ) : ℂ)*t + (((1/4 : ℝ) : ℂ)*(z x.2 * conj (z y.2)) +
      ((1/4 : ℝ) : ℂ)*(z x.1 * conj (z y.1))))
  have regroup (a b c d : ℂ) : (a+b)+(c+d) = (a+d)+(b+c) := by ring
  unfold term t
  rw [regroup, avg, avg]
  push_cast
  ring

end Distinctions.Observer.ReturnRoom.Errors


