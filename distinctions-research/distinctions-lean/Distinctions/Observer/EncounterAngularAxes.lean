module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite rotation test for portable angular memories

A pair of Cartesian triplets transforms as a three by three tensor.
Half turns about axes and signed coordinate exchanges suffice here.
Multiplying a coordinate reflection by minus the identity makes it a
proper rotation, with the two minus signs canceling on the tensor.

An operator commuting with these tests has symmetric coefficients in
the Cartesian basis. Its product with any other such operator is also
symmetric. Consequently every two commuting with the tests commute
with each other.
-/

noncomputable section
namespace Distinctions.Observer.EncounterAngular

open Matrix Finset
abbrev Axis := Fin 3
abbrev Box := Matrix Axis Axis ℂ

def unit (i j : Axis) : Box := Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

def oddAxis (r i j : Axis) : Bool := decide (r = i) ^^ decide (r = j)

def half (r : Axis) (x : Box) : Box :=
  Matrix.of fun i j => if oddAxis r i j then -x i j else x i j

def permute (a b : Axis) (x : Box) : Box :=
  Matrix.of fun i j => x (Equiv.swap a b i) (Equiv.swap a b j)

structure Invariant (T : Box →ₗ[ℂ] Box) : Prop where
  turn : ∀ r x, T (half r x) = half r (T x)
  swap : ∀ a b x, T (permute a b x) = permute a b (T x)

theorem half_unit (r i j : Axis) :
    half r (unit i j) = if oddAxis r i j then -unit i j else unit i j := by
  apply Matrix.ext
  intro a b
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := h
    cases hh : oddAxis r a b <;> simp [unit,half,hh]
  · split <;> simp [unit,half,h]

theorem permute_unit (a b i j : Axis) :
    permute a b (unit i j) = unit (Equiv.swap a b i) (Equiv.swap a b j) := by
  have h (k m : Axis) : Equiv.swap a b k = m ↔ k = Equiv.swap a b m := by
    exact Equiv.swap_apply_eq_iff
  apply Matrix.ext
  intro k m
  simp [unit,permute,h]

theorem matching : ∀ i j k l : Axis,
    (∀ r, oddAxis r i j = oddAxis r k l) →
    ∃ a b : Axis, Equiv.swap a b i = k ∧ Equiv.swap a b j = l := by decide

variable {T U : Box →ₗ[ℂ] Box}

theorem parity_zero (h : Invariant T) {i j k l r : Axis}
    (hm : oddAxis r i j ≠ oddAxis r k l) : T (unit i j) k l = 0 := by
  have he := congrArg (fun x : Box => x k l) (h.turn r (unit i j))
  rw [half_unit] at he
  have zero {z : ℂ} (hn : z = -z) : z = 0 := by
    have hh : 2*z = 0 := by rw [two_mul,← neg_eq_iff_add_eq_zero];exact hn.symm
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  cases a : oddAxis r i j <;> cases b : oddAxis r k l <;>
    simp [half,a,b] at he hm
  · exact zero he
  · exact zero he.symm

theorem symmetric (h : Invariant T) (i j k l : Axis) :
    T (unit i j) k l = T (unit k l) i j := by
  by_cases hm : ∀ r, oddAxis r i j = oddAxis r k l
  · obtain ⟨a,b,hk,hl⟩ := matching i j k l hm
    rw [← hk,← hl,← permute_unit,h.swap]
    rfl
  push_neg at hm
  obtain ⟨r,hr⟩ := hm
  rw [parity_zero h hr,parity_zero h (Ne.symm hr)]

theorem expand (x : Box) : x = ∑ i, ∑ j, x i j • unit i j := by
  apply Matrix.ext
  intro a b
  simp [Matrix.sum_apply,unit,ite_and]

theorem entries (T : Box →ₗ[ℂ] Box) (x : Box) (k l : Axis) :
    T x k l = ∑ i, ∑ j, x i j * T (unit i j) k l := by
  conv => lhs; rw [expand x]
  simp [map_sum,Matrix.sum_apply]

theorem commutant (h : Invariant T) (g : Invariant U) (x : Box) :
    T (U x) = U (T x) := by
  have c : Invariant (T.comp U) :=
    ⟨fun i y => by simp [g.turn,h.turn],fun i j y => by simp [g.swap,h.swap]⟩
  have unit_eq (i j : Axis) : T (U (unit i j)) = U (T (unit i j)) := by
    apply Matrix.ext
    intro k l
    have e := symmetric c i j k l
    simp only [LinearMap.comp_apply] at e
    rw [e,entries T,entries U (T (unit i j))]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    rw [symmetric h a b i j,symmetric g k l a b,mul_comm]
  rw [expand x]
  simp [map_sum,unit_eq]

end Distinctions.Observer.EncounterAngular
