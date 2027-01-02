module

public import Spacetime.Triangles

/-! G33 Records §§1–2. Conditional on the tested clean branch and the
per-visit bound, charge the probability of terminal loss only once. -/
@[expose] public section
namespace G33
open Finset

theorem loss_floor {Y L R C : ℝ} (h : Y ≤ L+R+C) (hl : 0 ≤ L) :
    max (Y+L-R-C) 0 / 2 ≤ L := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), max_le_iff]
  constructor <;> linarith

/-- Histories may overlap through time. Only their weighted loss budget
is bounded. No independence of the visits enters. -/
theorem lifetime {I : Type} (s : Finset I) (w Y L R C : I → ℝ)
    (reach : ∀ i ∈ s, 0 ≤ w i)
    (localBound : ∀ i ∈ s, Y i ≤ L i + R i + C i)
    (terminal : ∑ i ∈ s, w i * L i ≤ 1) :
    ∑ i ∈ s, w i * Y i ≤ 1 + ∑ i ∈ s, w i*(R i+C i) := by
  apply le_trans _ (add_le_add_left terminal (∑ i ∈ s, w i*(R i+C i)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← mul_add, ← add_assoc]
  exact mul_le_mul_of_nonneg_left (localBound i hi) (reach i hi)

/-- Aggregate mass reaching success n, loss on the way to success n+1.
Missing mass permits a segment never to reach another flag. -/
theorem tail (q loss : ℕ → ℝ) (start : q 0 ≤ 1)
    (mass : ∀ n, q (n+1)+loss n ≤ q n) (fair : ∀ n, q (n+1) ≤ loss n)
    (n : ℕ) : q n ≤ (1/2 : ℝ)^n := by
  induction n with
  | zero => simpa using start
  | succ n ih => rw [pow_succ]; linarith [mass n, fair n]

theorem attained (n : ℕ) :
    (1/2 : ℝ)^(n+1)+(1/2 : ℝ)^(n+1) = (1/2 : ℝ)^n := by
  rw [pow_succ]; ring

theorem recycled_loss :
    let p := fun _ : Bool × Bool => (1/2 : ℝ)
    (∀ i, p i ≤ p i + 0 + 0) ∧ 1 < ∑ i, p i := by
  intro p
  norm_num [p]
end G33
