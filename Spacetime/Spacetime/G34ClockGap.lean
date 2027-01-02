module

public import Spacetime.Triangles

/-! G34 ClockGap §2. Finite sector model. Compatibility tests must have
a common refinement. The two decoding bounds are physical hypotheses. -/
@[expose] public section
namespace G34
open Finset
variable {I : Type} [Fintype I]

theorem shared_sector (w : I → ℝ) (A H : I → Bool)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (a h : ℝ) (ha : 2*a ≤ 1 + ∑ i, if A i then w i else 0)
    (hh : 2*h ≤ 1 + ∑ i, if H i then w i else 0)
    (good : 3/2 < a+h) :
    ∃ i, 0 < w i ∧ A i = true ∧ H i = true := by
  by_contra fail
  have disj : (∑ i, if A i then w i else 0) + (∑ i, if H i then w i else 0) ≤ 1 := by
    rw [← total, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have := hw i
    split <;> split
    · by_cases hpos : 0 < w i
      · exact False.elim (fail ⟨i,hpos,by assumption,by assumption⟩)
      · linarith
    all_goals linarith
  linarith

/-- At equality, disjoint supports are possible for the scalar bounds. -/
theorem borderline :
    let w := fun _ : Bool => (1/2 : ℝ)
    (∑ i, w i) = 1 ∧
    2*(3/4 : ℝ) = 1 + ∑ i : Bool, (if i then w i else 0) ∧
    2*(3/4 : ℝ) = 1 + ∑ i : Bool, (if !i then w i else 0) ∧
    ¬∃ i : Bool, i = true ∧ (!i) = true := by
  intro w
  norm_num [w]

theorem compatible (inc : Bool → ℝ → ℝ) (d P K h' h E cost : ℝ)
    (strict : d ≠ 0 → inc false d ≠ inc true d)
    (same : inc false d = inc true d)
    (momentum : d = P+h-K-h')
    (H : Bool → ℝ → ℝ) (hin : H false h < H true h) (hout : H false h' < H true h')
    (k : Bool → Bool)
    (conserve : ∀ j, E + H j h = cost + H (k j) h') :
    d = 0 ∧ h' = h+(P-K) ∧ k = id ∧
    H true h' - H false h' = H true h - H false h ∧
    E = cost + H false h' - H false h := by
  have dz : d = 0 := by by_contra ne; exact strict ne same
  have x := conserve false
  have y := conserve true
  have ord : H (k false) h' < H (k true) h' := by linarith
  have e : k = id := by
    cases u : k false <;> cases v : k true <;> rw [u,v] at ord
    all_goals first | linarith | (funext i; cases i <;> simp [u,v])
  rw [e] at x y
  simp only [id_eq] at x y
  exact ⟨dz, by linarith, e, by linarith, by linarith⟩
end G34
