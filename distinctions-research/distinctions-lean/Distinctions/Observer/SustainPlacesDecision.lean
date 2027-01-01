module

public import Distinctions.Observer.SustainPlacesCubic
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Two challenges per direction

Use the projected question itself and a cubic function of that question
as the two joint tests. A successful local replacement must match or beat
both scores. This finite list suffices for the pair average, without a
diagonalization of the projected operator or a test of its sign function.
-/

namespace Distinctions.Observer.Places.Weight

open Matrix
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [StarRing A]
  (t : Weight A)

/-- G and H are the local signs, X and Y their projections. The four
moment identities express orthogonality of the residuals to X and X³.
J is a conserved total scaled to unit overlap with each image. -/
structure Trial (k : ℕ) (G H X Y J : Blocks ι A) : Prop where
  symmetric : Xᴴ = X
  firstSquare : Gᴴ * G = k • (1 : Blocks ι A)
  secondSquare : Hᴴ * H = k • (1 : Blocks ι A)
  firstLinear : t.pair X G = t.pair X X
  secondLinear : t.pair X H = t.pair X Y
  firstCubic : t.pair G (X * X * X) = t.pair X (X * X * X)
  secondCubic : t.pair H (X * X * X) = t.pair Y (X * X * X)
  firstTotal : t.pair X J = 1
  secondTotal : t.pair Y J = 1
  maximal : t.pair Y Y ≤ t.pair X X
  linearScore : t.pair X X ≤ |t.pair X H|
  cubicScore : t.pair X ((3*k) • X - X * X * X) ≤ ((2*k : ℕ) : ℝ) * |t.pair X H|

theorem equal_images {k : ℕ} {G H X Y J : Blocks ι A} (h : t.Trial k G H X Y J) :
    X = Y := by
  have score := h.linearScore
  rw [h.secondLinear] at score
  exact t.same_image h.maximal score h.firstTotal h.secondTotal

theorem challenges {k : ℕ} {G H X Y J D : Blocks ι A} (h : t.Trial k G H X Y J)
    (difference : G - H = D + D) : t.Test k D X := by
  have eq := t.equal_images h
  refine ⟨h.symmetric, ?_, G, H, difference, h.firstSquare, h.secondSquare, h.firstCubic, ?_⟩
  · have score := h.cubicScore
    rw [h.secondLinear, ← eq, abs_of_nonneg (t.square_nonneg _)] at score
    exact score
  · rw [eq]
    simpa only [eq] using h.secondCubic

variable (cyclic : ∀ a b, t.read (a*b) = t.read (b*a))
include cyclic

/-- The hypotheses contain no support equation. The output includes all
diagonal blocks, the common image, its score and the exact average. -/
theorem decide_pair (G H X Y J : ι → Blocks ι A) (E : ι → A)
    (basis : ∀ a, G a - H a = bridge a + bridge a)
    (total : ∀ a, J a = G a + H a + Matrix.diagonal (fun _ => E a))
    (normG : ∀ a, t.pair (G a) (G a) = 1)
    (normH : ∀ a, t.pair (H a) (H a) = 1)
    (orth : ∀ a, t.pair (G a) (H a) = 0)
    (single : ∀ a, t.Trial 1 (G a) (H a) (X a) (Y a) (J a))
    (two : ∀ a b, a ≠ b → ∃ T, t.Trial 2
      (G a + G b) (H a + H b) (X a + X b) (Y a + Y b) T) (a : ι) :
    (∀ i, X a i i = 0) ∧ X a = Y a ∧ t.pair (X a) (X a) = 1/2 ∧
      X a + X a = G a + H a := by
  have support : Supported X := by
    apply t.tested_support cyclic (fun i => t.challenges (single i) (basis i))
    intro i j ne
    obtain ⟨T,h⟩ := two i j ne
    apply t.challenges h
    calc
      _ = (G i - H i) + (G j - H j) := by abel
      _ = _ := by rw [basis, basis]; abel
  have h := single a
  have score := h.linearScore
  rw [h.secondLinear] at score
  exact ⟨support.diagonal_zero a,
    t.pair_average support a (G a) (H a) (Y a) (J a) (E a) (total a)
      (normG a) (normH a) (orth a) h.firstLinear h.secondLinear
      h.firstTotal h.secondTotal h.maximal score⟩

end Distinctions.Observer.Places.Weight
