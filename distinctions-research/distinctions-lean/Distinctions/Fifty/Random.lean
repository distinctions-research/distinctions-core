module

public import Distinctions.Fifty.Quadratic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Filter.Finite

@[expose] public section

/-!
# Randomization with certainty

A tape selects a finite decision tree. For each permutation separately,
a good tape gives a permitted tree, returns the right answer, and uses
at most k probes on that permutation. Good tapes need only be typical
for each input, with the typical sets allowed to depend on the input.

A proper filter suffices. In particular one can specialize to the
almost-everywhere filter of a probability measure on tapes. No assertion
about expected costs or bounded error is made.
-/

namespace Distinctions.Fifty.Adaptive
open Filter

variable {α β Ω : Type*}

theorem finite_supported (D : Finset α) :
    Finite {π : Equiv.Perm α // Supported D π} := by
  classical
  have hmem (π : {π : Equiv.Perm α // Supported D π}) (i : D) : π.val i.val ∈ D := by
    by_contra hn
    have h := π.property _ hn
    exact hn ((π.val.injective h).symm ▸ i.property)
  let f : {π : Equiv.Perm α // Supported D π} → (↥D → ↥D) :=
    fun π i => ⟨π.val i.val,hmem π i⟩
  apply Finite.of_injective f
  intro π σ he
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ D
  · exact congrArg Subtype.val (congrFun he ⟨i,hi⟩)
  exact (π.property i hi).trans (σ.property i hi).symm

def TapeBudgets (F : Filter Ω) (D : Finset α) (allowed : α → β → Prop)
    (read : β → α → Bool) : Set ℕ :=
  {k | ∃ T : Ω → Tree α β, ∀ π, Supported D π → ∀ᶠ ω in F,
    Tree.Permitted D allowed (T ω) ∧
    (Tree.answer read π (T ω) = true ↔ π = 1) ∧
    (Tree.path read π (T ω)).length ≤ k}

/-- Intersect the good-tape sets over the finitely many supported inputs.
One tape in the intersection supplies a deterministic audit. -/
theorem tape_eq (F : Filter Ω) [F.NeBot] (D : Finset α)
    (allowed : α → β → Prop) (read : β → α → Bool) :
    TapeBudgets F D allowed read = Budgets D allowed read := by
  ext k
  constructor
  · rintro ⟨T,hT⟩
    haveI := finite_supported D
    have hall : ∀ᶠ ω in F, ∀ π : {π : Equiv.Perm α // Supported D π},
        Tree.Permitted D allowed (T ω) ∧
        (Tree.answer read π.val (T ω) = true ↔ π.val = 1) ∧
        (Tree.path read π.val (T ω)).length ≤ k :=
      eventually_all.mpr fun π => hT π.val π.property
    obtain ⟨ω,hω⟩ := hall.exists
    exact ⟨T ω,(hω ⟨1,fun _ _ => rfl⟩).1,
      fun π hπ => (hω ⟨π,hπ⟩).2.1,fun π hπ => (hω ⟨π,hπ⟩).2.2⟩
  · rintro ⟨T,hp,hc,hk⟩
    exact ⟨fun _ => T,fun π hπ => Eventually.of_forall fun _ => ⟨hp,hc π hπ,hk π hπ⟩⟩

end Distinctions.Fifty.Adaptive

namespace Distinctions.Fifty
open Adaptive

variable {Ω : Type*}

def tapePrices (F : Filter Ω) (vs : List ℕ) :=
  TapeBudgets F active (fun _ v => v ∈ vs) Nat.testBit

theorem tape_prices (F : Filter Ω) [F.NeBot] :
    IsLeast (tapePrices F (affine easy)) 64 ∧ IsLeast (tapePrices F (affine hard)) 65 ∧
      IsLeast (tapePrices F (masks (quadratic easy))) 36 ∧
      IsLeast (tapePrices F (masks (quadratic hard))) 36 := by
  simp only [tapePrices,tape_eq]
  exact adaptive_prices

end Distinctions.Fifty
