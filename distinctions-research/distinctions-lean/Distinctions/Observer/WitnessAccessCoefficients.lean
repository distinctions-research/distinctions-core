module

public import Distinctions.Observer.WitnessAccessResident
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

@[expose] public section

/-!
# What two overlapping turns force

Write a two-resident control as a block matrix. Each block acts on the
resident shared by both tests. Keeping both outside indices free reads
the coefficient commutators directly from the overlapping commutator.
-/

namespace Distinctions.Observer.WitnessAccess.Resident

variable {B C A : Type*} [Ring A]

/-- Extend a block matrix by the identity on the second outside resident. -/
def onFirst (C : Type*) [DecidableEq C] (X : Matrix B B A) :
    Matrix (B × C) (B × C) A :=
  Matrix.of fun p q => if p.2 = q.2 then X p.1 q.1 else 0

/-- Extend a block matrix by the identity on the first outside resident. -/
def onSecond (B : Type*) [DecidableEq B] (Y : Matrix C C A) :
    Matrix (B × C) (B × C) A :=
  Matrix.of fun p q => if p.1 = q.1 then Y p.2 q.2 else 0

variable [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

theorem first_then_second (X : Matrix B B A) (Y : Matrix C C A) (i j : B) (k l : C) :
    (onFirst C X * onSecond B Y) (i,k) (j,l) = X i j * Y k l := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, onFirst, onSecond, ite_mul, mul_ite]

theorem second_then_first (X : Matrix B B A) (Y : Matrix C C A) (i j : B) (k l : C) :
    (onSecond B Y * onFirst C X) (i,k) (j,l) = Y k l * X i j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, onFirst, onSecond, ite_mul, mul_ite]

/-- No basis of independent factors is needed. The outside residents may
even have different dimensions. -/
theorem overlap_iff_blocks (X : Matrix B B A) (Y : Matrix C C A) :
    onFirst C X * onSecond B Y = onSecond B Y * onFirst C X ↔
    ∀ i j k l, X i j * Y k l = Y k l * X i j := by
  constructor
  · intro h i j k l
    rw [← first_then_second, h, second_then_first]
  · intro h
    apply Matrix.ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [first_then_second, second_then_first, h]

/-- The coefficient algebra on the shared resident. -/
def blocks (X : Matrix B B A) : Set A := {a | ∃ i j, X i j = a}

variable (K : Type*) [CommSemiring K] [Algebra K A]

/-- Every pair of generated elements commutes, even when the two block
matrices are distinct. Take X = Y for an abelian coefficient algebra. -/
theorem overlap_algebras {X : Matrix B B A} {Y : Matrix C C A}
    (h : onFirst C X * onSecond B Y = onSecond B Y * onFirst C X)
    {a b : A} (ha : a ∈ Algebra.adjoin K (blocks X)) (hb : b ∈ Algebra.adjoin K (blocks Y)) :
    Commute a b := by
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb
  rintro _ ⟨k,l,rfl⟩
  apply Commute.symm
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha
  rintro _ ⟨i,j,rfl⟩
  exact ((overlap_iff_blocks X Y).mp h i j k l).symm

/-- Recover the entire commutative algebra from two successful routes
through one reversible turn, in the indicated block order. -/
theorem transported_algebra {X : Matrix B B A} {S M L : Matrix (B × B) (B × B) A}
    (left : L * M = 1) (base : S * M = M * onFirst B X)
    (changed : S * (M * onSecond B X) = (M * onSecond B X) * onFirst B X)
    {a b : A} (ha : a ∈ Algebra.adjoin K (blocks X)) (hb : b ∈ Algebra.adjoin K (blocks X)) :
    Commute a b := by
  exact overlap_algebras K ((changed_turn_iff_commutes _ left base).mp changed) ha hb

end Distinctions.Observer.WitnessAccess.Resident
