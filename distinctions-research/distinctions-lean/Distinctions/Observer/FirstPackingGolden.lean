module

public import Distinctions.Observer.FirstPacking
public import Distinctions.Observer.FirstPackingOrder

@[expose] public section

/-!
# Coherent dimension from common-date overlap tests

Index a signed pulse history of length N by j, the number of negative
pulses. For j < N the last pulse may always be positive. Only the
tests with both indices on the selected arc are used.
-/

noncomputable section
namespace Distinctions.Observer.FirstPacking

open Matrix

variable {I : Type} [Fintype I] {N : ℕ} {d : ℝ}

theorem golden (p : ℕ → I → ℂ) (hp : ∀ i < N, star (p i) ⬝ᵥ p i = (1:ℂ))
    (hd : 0 ≤ d) (h : ∀ i < N, ∀ j < N, arc i ≤ 1/4 → arc j ≤ 1/4 → i ≠ j →
      ‖star (p i) ⬝ᵥ p j‖ * |Real.sin (Real.pi * (phase N i - phase N j))| ≤ 277*d) :
    ((N / 5 : ℕ) : ℝ) / (1 + 4 * (840 * (N : ℝ) * d)^2) ≤ Fintype.card I := by
  obtain ⟨f,hf,hs⟩ := ordered N
  refine bound (fun i => p (f i)) (fun i => hp _ (hf i).1) (count N) ?_
  intro i j hij
  have hn : f i ≠ f j := fun he => hij (hs.injective (congrArg arc he))
  have h₀ := h (f i) (hf i).1 (f j) (hf j).1 (hf i).2 (hf j).2 hn
  have h₁ := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg N)
  have h₂ := mul_le_mul_of_nonneg_left (separation hf hs i j)
    (norm_nonneg (star (p (f i)) ⬝ᵥ p (f j)))
  linarith only [h₁,h₂,mul_nonneg (Nat.cast_nonneg N) hd]

end Distinctions.Observer.FirstPacking
