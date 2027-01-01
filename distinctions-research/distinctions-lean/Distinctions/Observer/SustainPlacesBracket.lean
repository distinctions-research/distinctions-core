module

public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Detecting a pair inside its parent family

The bracket of the conserved pair sum with a second total is supported
on the same pair. One local anticommutation suffices to prove it nonzero.
-/

namespace Distinctions.Observer.Places

variable {A : Type*} [Ring A] [Nontrivial A]

/-- F and H are two different axes on one site. G and K belong to the
other site. Only the relations used by the argument are required. -/
theorem pair_bracket_ne {F G H K : A} (cancel : ∀ x y : A, x+x = y+y → x = y)
    (f : F*F = 1) (h : H*H = 1) (anti : F*H = -(H*F))
    (fg : Commute F G) (fk : Commute F K) (gh : Commute G H) :
    (F+G)*(H+K) - (H+K)*(F+G) ≠ 0 := by
  intro zero
  have c : Commute (F+G) (H+K) := sub_eq_zero.mp zero
  have r : Commute (F+G) F := (Commute.refl _).add_left fg.symm
  have other := (r.mul_right c).mul_right r
  have flip : F*(H+K)*F = -H+K := by
    rw [mul_add, add_mul, anti, neg_mul, mul_assoc, f, mul_one, fk.eq, mul_assoc, f, mul_one]
  rw [flip] at other
  have doubled := c.sub_right other
  rw [show (H+K) - (-H+K) = H+H by abel] at doubled
  have half : (F+G)*H = H*(F+G) := by
    apply cancel
    rw [← mul_add, ← add_mul, doubled.eq]
  rw [add_mul, mul_add, gh.eq] at half
  have both := add_right_cancel half
  have z : F * H = 0 := by
    apply cancel
    have neg : F * H = -(F * H) := anti.trans (congrArg Neg.neg both.symm)
    rw [add_zero]
    exact (congrArg (fun x => F*H + x) neg).trans (add_neg_cancel _)
  have one : (1 : A) = 0 := by
    calc
      _ = F * (F * H) * H := by rw [← mul_assoc, f, one_mul, h]
      _ = 0 := by rw [z, mul_zero, zero_mul]
  exact one_ne_zero one

/-- If the parent family contains this bracket, restriction to the
outside observables cannot be faithful on that family. -/
theorem outside_kernel {F G H K E : A} (cancel : ∀ x y : A, x+x = y+y → x = y)
    (f : F*F = 1) (h : H*H = 1) (anti : F*H = -(H*F))
    (fg : Commute F G) (fk : Commute F K) (gh : Commute G H)
    (rest : Commute (F+G) E)
    (family outside : A → Prop)
    (ideal : family ((F+G)*(H+K+E) - (H+K+E)*(F+G)))
    (separate : ∀ Z, outside Z → Commute Z (F+G) ∧ Commute Z (H+K)) :
    ∃ B, family B ∧ B ≠ 0 ∧ ∀ Z, outside Z → Commute Z B := by
  have remove : (F+G)*(H+K+E) - (H+K+E)*(F+G) = (F+G)*(H+K) - (H+K)*(F+G) := by
    rw [mul_add (F+G) (H+K) E, add_mul (H+K) E, rest.eq]
    abel
  rw [remove] at ideal
  refine ⟨_,ideal,pair_bracket_ne cancel f h anti fg fk gh,fun Z hz => ?_⟩
  obtain ⟨u,v⟩ := separate Z hz
  exact (u.mul_right v).sub_right (v.mul_right u)

end Distinctions.Observer.Places
