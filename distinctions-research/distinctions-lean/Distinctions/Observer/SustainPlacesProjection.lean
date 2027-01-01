module

public import Distinctions.Observer.SustainPlacesDecision

@[expose] public section

/-!
# A finite replacement criterion for orthogonal projections

Keep the assumptions on the projection separate from the score challenge.
The projection need only preserve adjoints, fix the total and have a range
closed under cubes. The moment identities then follow automatically.
-/

namespace Distinctions.Observer.Places.Weight

open Matrix
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [StarRing A]
  (t : Weight A)

structure Projector (P : Blocks ι A → Blocks ι A) : Prop where
  additive : ∀ x y, P (x + y) = P x + P y
  adjoint : ∀ x, P xᴴ = (P x)ᴴ
  retract : ∀ x, P (P x) = P x
  symmetric : ∀ x y, t.pair (P x) y = t.pair x (P y)
  cubes : ∀ x, P (P x * P x * P x) = P x * P x * P x

/-- The score of H competes with two joint challenges. -/
structure Wins (P : Blocks ι A → Blocks ι A) (k : ℕ) (G H : Blocks ι A) : Prop where
  maximal : t.pair (P H) (P H) ≤ t.pair (P G) (P G)
  linear : t.pair (P G) (P G) ≤ |t.pair (P G) H|
  cubic : t.pair (P G) ((3*k) • P G - P G * P G * P G) ≤
    ((2*k : ℕ) : ℝ) * |t.pair (P G) H|

variable {P : Blocks ι A → Blocks ι A}

theorem projected_trial (p : t.Projector P) {k : ℕ} {G H J : Blocks ι A}
    (won : t.Wins P k G H) (adj : Gᴴ = G)
    (g : Gᴴ * G = k • (1 : Blocks ι A)) (h : Hᴴ * H = k • (1 : Blocks ι A))
    (conserved : P J = J) (first : t.pair G J = 1) (second : t.pair H J = 1) :
    t.Trial k G H (P G) (P H) J where
  symmetric := by rw [← p.adjoint, adj]
  firstSquare := g
  secondSquare := h
  firstLinear := by rw [p.symmetric (P G) G |>.symm, p.retract]
  secondLinear := by rw [p.symmetric (P G) H |>.symm, p.retract]
  firstCubic := by rw [p.symmetric G, p.cubes]
  secondCubic := by rw [p.symmetric H, p.cubes]
  firstTotal := by rw [p.symmetric, conserved, first]
  secondTotal := by rw [p.symmetric, conserved, second]
  maximal := won.maximal
  linearScore := won.linear
  cubicScore := won.cubic

/-- A sign family on one site. Anticommutation supplies the correct
normalization on sums of distinct axes. -/
structure Axes (G : ι → Blocks ι A) : Prop where
  self : ∀ a, (G a)ᴴ = G a
  square : ∀ a, G a * G a = 1
  anti : ∀ a b, a ≠ b → G a * G b = -(G b * G a)

theorem axes_norm {G : ι → Blocks ι A} (g : Axes G) {a b : ι} (ne : a ≠ b) :
    (G a + G b)ᴴ * (G a + G b) = (2 : ℕ) • (1 : Blocks ι A) := by
  rw [conjTranspose_add, g.self, g.self, add_mul, mul_add, mul_add, g.square, g.square,
    g.anti a b ne, two_nsmul]
  abel

/-- No moments, support restrictions or preselected average are inputs.
All axes and all unordered sums of two different axes must pass. -/
theorem projected_pair (cyclic : ∀ x y, t.read (x*y) = t.read (y*x))
    (p : t.Projector P) (G H J : ι → Blocks ι A) (E : ι → A)
    (g : Axes G) (h : Axes H)
    (basis : ∀ a, G a - H a = bridge a + bridge a)
    (total : ∀ a, J a = G a + H a + Matrix.diagonal (fun _ => E a))
    (conserved : ∀ a, P (J a) = J a)
    (normG : ∀ a, t.pair (G a) (G a) = 1)
    (normH : ∀ a, t.pair (H a) (H a) = 1)
    (orth : ∀ a, t.pair (G a) (H a) = 0)
    (readG : ∀ a b, t.pair (G a) (J b) = if a = b then 1 else 0)
    (readH : ∀ a b, t.pair (H a) (J b) = if a = b then 1 else 0)
    (single : ∀ a, t.Wins P 1 (G a) (H a))
    (double : ∀ a b, a ≠ b → t.Wins P 2 (G a + G b) (H a + H b)) (a : ι) :
    (∀ i, P (G a) i i = 0) ∧ P (G a) = P (H a) ∧ t.pair (P (G a)) (P (G a)) = 1/2 ∧
      P (G a) + P (G a) = G a + H a := by
  apply t.decide_pair cyclic G H (fun b => P (G b)) (fun b => P (H b)) J E
    basis total normG normH orth _ _ a
  · intro b
    refine t.projected_trial p (single b) (g.self _) ?_ ?_ (conserved _) ?_ ?_
    · rw [g.self, g.square, one_smul]
    · rw [h.self, h.square, one_smul]
    · simp [readG]
    · simp [readH]
  · intro b c ne
    refine ⟨J b, ?_⟩
    rw [← p.additive, ← p.additive]
    refine t.projected_trial p (double b c ne) ?_ (axes_norm g ne) (axes_norm h ne) (conserved b) ?_ ?_
    · rw [conjTranspose_add, g.self, g.self]
    · simp [t.plus_left, readG, ne.symm]
    · simp [t.plus_left, readH, ne.symm]

end Distinctions.Observer.Places.Weight
