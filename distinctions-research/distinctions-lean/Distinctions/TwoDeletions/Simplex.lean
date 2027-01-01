module

public import Distinctions.TwoDeletions.Reduction
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! # Two deletions, pp. 5 and 7. The repeated simplex -/

noncomputable section
namespace Distinctions.TwoDeletions
open Finset

variable {d k : ℕ}

private def vertex : Option (Fin d) → Point (Fin d)
  | none => -(∑ i : Fin d, (LinearMap.proj i : Point (Fin d)))
  | some i => LinearMap.proj i

private theorem vertex_none (u : Fin d → ℝ) :
    vertex none u = -∑ i, u i := by
  simp [vertex, LinearMap.sum_apply]

private theorem simplex_covers (u : Fin d → ℝ) : ∃ i, 0 ≤ vertex i u := by
  by_cases h : ∃ i, 0 ≤ u i
  · obtain ⟨i, hi⟩ := h
    exact ⟨some i, hi⟩
  refine ⟨none, ?_⟩
  rw [vertex_none]
  exact neg_nonneg.mpr (sum_nonpos (fun i _ => (lt_of_not_ge (fun hi => h ⟨i, hi⟩)).le))

private theorem isolate (j : Option (Fin d)) :
    ∃ u : Fin d → ℝ, ∀ i, 0 ≤ vertex i u ↔ i = j := by
  cases j with
  | none =>
    refine ⟨fun _ => -1, ?_⟩
    rintro (_|i)
    · simp [vertex_none]
    · change 0 ≤ (-1:ℝ) ↔ some i = none
      simp
  | some j =>
    let u : Fin d → ℝ := fun i => (if i = j then (d : ℝ) + 1 else 0) - 1
    refine ⟨u, ?_⟩
    rintro (_|i)
    · simp [vertex_none, u, sum_sub_distrib]
    · change 0 ≤ u i ↔ some i = some j
      by_cases hi : i = j <;> simp [u, hi]

private def copies (d k : ℕ) (i : Option (Fin d) × Fin k) : Point (Fin d) :=
  vertex i.1

private theorem copies_minimal (d t : ℕ) : Minimal (copies d (t+1)) (t+1) := by
  constructor
  · intro u
    obtain ⟨i, hi⟩ := simplex_covers u
    have hs : ({i} : Finset (Option (Fin d))) ×ˢ (univ : Finset (Fin (t+1))) ⊆
        hits (copies d (t+1)) u := by
      rintro ⟨j,k⟩ hj
      have he : j = i := mem_singleton.mp (mem_product.mp hj).1
      subst j
      exact mem_hits.mpr hi
    simpa using card_le_card hs
  · rintro ⟨j,k⟩
    obtain ⟨u, hu⟩ := isolate j
    refine ⟨u, mem_hits.mpr ((hu j).mpr rfl), ?_⟩
    have he : hits (copies d (t+1)) u =
        ({j} : Finset (Option (Fin d))) ×ˢ (univ : Finset (Fin (t+1))) := by
      ext ⟨i,h⟩
      simp [copies, hu, eq_comm]
    rw [he]
    simp

theorem repeated_simplex (d t : ℕ) :
    (d+1)*(t+1) ∈ coreSizes d t :=
  ⟨Fin d, Option (Fin d) × Fin (t+1), inferInstance, inferInstance,
    copies d (t+1), Fintype.card_fin _, by simp, copies_minimal d t⟩

/-- In positive dimension, every vertex can be excluded by a direction
isolating a different vertex. The repeated points are therefore nonzero. -/
theorem repeated_simplex_nonzero (hd : 1 ≤ d) (t : ℕ) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (F : V → Point I),
      Fintype.card I = d ∧ Fintype.card V = (d+1)*(t+1) ∧
      Minimal F (t+1) ∧ ∀ i, F i ≠ 0 := by
  refine ⟨Fin d, Option (Fin d) × Fin (t+1), inferInstance, inferInstance,
    copies d (t+1), Fintype.card_fin _, by simp, copies_minimal d t, ?_⟩
  rintro ⟨i,k⟩ he
  change vertex i = (0 : Point (Fin d)) at he
  obtain ⟨j,hj⟩ : ∃ j : Option (Fin d), i ≠ j := by
    cases i with
    | none => exact ⟨some ⟨0, hd⟩, by simp⟩
    | some _ => exact ⟨none, by simp⟩
  obtain ⟨u,hu⟩ := isolate j
  exact hj ((hu i).mp (by rw [he]; simp))

/-- A repeated tetrahedron gives the 4(t+1) lower bound in dimension three. -/
theorem tetrahedron (t : ℕ) : 4*(t+1) ∈ coreSizes 3 t :=
  repeated_simplex 3 t

/-- Rank-one edges are singletons, so the transversal bound is immediate. -/
theorem dimension_one (t : ℕ) : IsGreatest (coreSizes 1 t) (2*(t+1)) := by
  refine ⟨repeated_simplex 1 t, ?_⟩
  intro n hn
  rcases reduction hn with h|⟨V, dec, H, hc, hr, rfl⟩
  · exact h
  obtain ⟨s, hs, hcard⟩ := hc.exists_eq
  have he : H.biUnion id ⊆ s := by
    intro i hi
    obtain ⟨e, he, hie⟩ := mem_biUnion.mp hi
    obtain ⟨x, hx, hxs⟩ := hs e he
    exact (card_le_one.mp (hr e he) x hx i hie) ▸ hxs
  have := card_le_card he
  omega

end Distinctions.TwoDeletions
