module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace Distinctions.Before
variable {X : Type} [DecidableEq X]

/-- Each route first applies a detour, then issues the actual command,
and finally undoes the same detour. -/
def vote (D : Fin 5 → Equiv.Perm X) (F : Equiv.Perm X) (x : X) (i : Fin 5) :=
  (D i).symm (F (D i x))

/-- The direct command is wrong at at most two distinct inputs, or the
direct command is correct and at most two detours have changed. -/
theorem few_bad_routes (D : Fin 5 → Equiv.Perm X) (F F₀ : Equiv.Perm X) (x : X)
    (damage :
      (Function.Injective (fun i => D i x) ∧ (∀ i, F₀ (D i x) = D i (F₀ x)) ∧
        ∃ a b, ∀ t, t ≠ a → t ≠ b → F t = F₀ t) ∨
      (F = F₀ ∧ ∃ i j, ∀ k, k ≠ i → k ≠ j → F₀ (D k x) = D k (F₀ x))) :
    (Finset.univ.filter (fun i => vote D F x i ≠ F₀ x)).card ≤ 2 := by
  let bad := Finset.univ.filter (fun i => vote D F x i ≠ F₀ x)
  change bad.card ≤ 2
  rcases damage with ⟨hinj, hcomm, a, b, hi⟩ | ⟨rfl, i, j, hj⟩
  · have sub : bad.image (fun i => D i x) ⊆ ({a,b} : Finset X) := by
      intro u hu
      obtain ⟨i, hbad, rfl⟩ := Finset.mem_image.mp hu
      by_contra hn
      have hne := (Finset.mem_filter.mp hbad).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      apply hne
      unfold vote
      rw [hi _ hn.1 hn.2, hcomm, Equiv.symm_apply_apply]
    rw [← Finset.card_image_of_injective bad hinj]
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  · have sub : bad ⊆ ({i,j} : Finset (Fin 5)) := by
      intro k hk
      by_contra hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      apply (Finset.mem_filter.mp hk).2
      unfold vote
      rw [hj k hn.1 hn.2, Equiv.symm_apply_apply]
    exact (Finset.card_le_card sub).trans Finset.card_le_two

theorem majority (v : Fin 5 → X) (u : X)
    (few : (Finset.univ.filter (fun i => v i ≠ u)).card ≤ 2) :
    3 ≤ (Finset.univ.filter (fun i => v i = u)).card := by
  have cov : (Finset.univ : Finset (Fin 5)) ⊆
      Finset.univ.filter (fun i => v i ≠ u) ∪ Finset.univ.filter (fun i => v i = u) := by
    intro i _
    by_cases h : v i = u <;> simp [h]
  have cnt := (Finset.card_le_card cov).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ, Fintype.card_fin] at cnt
  omega

omit [DecidableEq X] in
theorem locate_partner (F : Equiv.Perm X) (y u : X) (eq : F y = u) :
    F.symm u = y := by rw [← eq, Equiv.symm_apply_apply]
end Distinctions.Before
