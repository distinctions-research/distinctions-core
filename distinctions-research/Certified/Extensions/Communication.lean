module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Local evidence and global computation, §4
# Shared computation, §§1,7 and Observation thresholds, §1
# The last bit, §§1,3 and Composition and entropy, §2

Message cost is represented by alphabet cardinality. All counts are exact.
The displacement theorem uses arbitrary permutation couplings, indexed
by the proposed displacements, and arbitrary success sets.
-/
namespace Distinctions.Communication
open Finset
variable {X I M Y O Z : Type}

def Compatible (view : I → X → O) (want : I → X → Y) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ i, view i x = view i y → want i x = want i y

def Decodes (view : I → X → O) (want : I → X → Y) (E : X → M) : Prop :=
  ∃ D : I → M → O → Y, ∀ x i, D i (E x) (view i x) = want i x

/-- Exact, nonlinear decoding is equivalent to compatibility on each fiber. -/
theorem fiber_criterion [Nonempty Y] (view : I → X → O) (want : I → X → Y) (E : X → M) :
    Decodes view want E ↔ ∀ m, Compatible view want {x | E x = m} := by
  classical
  constructor
  · rintro ⟨D,hD⟩ m x (hx : E x = m) y (hy : E y = m) i h
    rw [← hD x i, ← hD y i, hx, hy, h]
  · intro h
    let D (i : I) (m : M) (o : O) : Y :=
      if p : ∃ x, E x = m ∧ view i x = o then want i p.choose else Classical.arbitrary Y
    refine ⟨D, ?_⟩
    intro x i
    have p : ∃ y, E y = E x ∧ view i y = view i x := ⟨x,rfl,rfl⟩
    dsimp only [D]
    rw [dite_eq_left p]
    exact h (E x) _ p.choose_spec.1 x rfl i p.choose_spec.2

/-- A cover by compatible cells suffices, even for overlapping cells. -/
theorem cover [Nonempty Y] {view : I → X → O} {want : I → X → Y} (s : M → Set X)
    (hc : ∀ m, Compatible view want (s m)) (all : ∀ x, ∃ m, x ∈ s m) :
    ∃ E : X → M, Decodes view want E := by
  classical
  refine ⟨fun x => (all x).choose, (fiber_criterion ..).mpr ?_⟩
  intro m x hx y hy
  change (all x).choose = m at hx
  change (all y).choose = m at hy
  exact hc m x (hx ▸ (all x).choose_spec) y (hy ▸ (all y).choose_spec)

/-- Nonlinear fixed-message fan-out bound. Each changed input has at most
a affected readers. The set of changed private views only needs to be covered. -/
theorem fanout [Fintype I] [DecidableEq I] [DecidableEq Y]
    (V : I → X → O) (D : I → M → O → Y) (m : M) (x y : X)
    (touched : Finset Z) (out : Z → Finset I) (a : ℕ)
    (bound : ∀ z ∈ touched, (out z).card ≤ a)
    (dep : ∀ i, V i x ≠ V i y → ∃ z ∈ touched, i ∈ out z) :
    (univ.filter (fun i => D i m (V i x) ≠ D i m (V i y))).card ≤ touched.card * a := by
  calc
    _ ≤ (touched.biUnion out).card := by
      apply card_le_card
      intro i hi
      apply mem_biUnion.mpr
      apply dep
      exact fun e => (mem_filter.mp hi).2 (congrArg (D i m) e)
    _ ≤ ∑ z ∈ touched, (out z).card := card_biUnion_le
    _ ≤ ∑ _z ∈ touched, a := sum_le_sum bound
    _ = _ := by simp

/-- Generic counting converse on successful inputs. -/
theorem count_success [Fintype M] [DecidableEq X] (E : X → M)
    (good : Finset X) (s : M → Finset X) (cap : ℕ)
    (onGood : ∀ x ∈ good, x ∈ s (E x)) (limit : ∀ m, (s m).card ≤ cap) :
    good.card ≤ Fintype.card M * cap := by
  calc
    _ ≤ (univ.biUnion s).card := card_le_card fun x hx =>
      mem_biUnion.mpr ⟨E x,mem_univ _,onGood x hx⟩
    _ ≤ ∑ m, (s m).card := card_biUnion_le
    _ ≤ ∑ _m : M, cap := sum_le_sum fun m _ => limit m
    _ = _ := by simp

/-- The distributional displacement inequality in integer form.
The ambient input is uniform. For every translation, the target of any
successful pair has to lie in the indicated ball for its *actual* message. -/
theorem displacement [Fintype X] [Fintype M] [Fintype Z]
    [DecidableEq X] [DecidableEq Z] [DecidableEq Y]
    (shift : Z → X ≃ X) (target : X → Y) (E : X → M)
    (good : Finset X) (balls : X → M → Finset Y) (vol : ℕ)
    (distinct : ∀ x, Function.Injective (fun z => target (shift z x)))
    (size : ∀ x m, (balls x m).card ≤ vol)
    (near : ∀ x z, shift z x ∈ good → target (shift z x) ∈ balls x (E (shift z x))) :
    Fintype.card Z * good.card ≤ Fintype.card X * (Fintype.card M * vol) := by
  let hits (x : X) := univ.filter (fun z => shift z x ∈ good)
  have bound (x : X) : (hits x).card ≤ Fintype.card M * vol := by
    let s (m : M) := univ.filter (fun z => target (shift z x) ∈ balls x m)
    apply count_success (fun z => E (shift z x)) _ s
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,near x z (mem_filter.mp hz).2⟩
    · intro m
      apply le_trans _ (size x m)
      exact card_le_card_of_injOn (fun z => target (shift z x))
        (fun z hz => (mem_filter.mp hz).2) (distinct x).injOn
  have tally (z : Z) : (∑ x, if shift z x ∈ good then 1 else 0 : ℕ) = good.card := by
    rw [Fintype.sum_equiv (shift z) _ (fun y => if y ∈ good then 1 else 0)
      (fun x => rfl), ← card_filter]
    simp
  calc
    _ = ∑ _z : Z, good.card := by simp
    _ = ∑ z : Z, ∑ x : X, if shift z x ∈ good then 1 else 0 := by
      exact sum_congr rfl fun z _ => (tally z).symm
    _ = ∑ x, (hits x).card := by rw [sum_comm]; simp only [hits,card_filter]
    _ ≤ ∑ _x : X, Fintype.card M * vol := sum_le_sum fun x _ => bound x
    _ = _ := by simp
end Distinctions.Communication
