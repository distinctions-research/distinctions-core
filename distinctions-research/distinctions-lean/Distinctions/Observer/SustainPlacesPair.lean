module

public import Distinctions.Observer.SustainPlacesBlocks
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# From support to the pair average

In a real trace pairing, a successor matching the global score must have
the same projected sign as the maximal contributor. Once the polarized
support test removes every outside term of the conserved sum, the two
local signs already account for the entire squared length.
-/

namespace Distinctions.Observer.Places

open Matrix

/-- The external trace may be the real part of a normalized matrix trace.
The normalization of the four internal blocks can be included here. -/
structure Weight (A : Type*) [Ring A] [StarRing A] where
  read : A →+ ℝ
  adjoint : ∀ x, read (star x) = read x
  positive : ∀ x, 0 ≤ read (star x * x)
  faithful : ∀ x, read (star x * x) = 0 → x = 0

namespace Weight
variable {ι A : Type*} [Fintype ι] [Ring A] [StarRing A]
  (t : Weight A)

def pair (X Y : Blocks ι A) : ℝ := t.read (Xᴴ * Y).trace

theorem symm (X Y : Blocks ι A) : t.pair X Y = t.pair Y X := by
  rw [pair, pair, ← t.adjoint (Xᴴ * Y).trace, ← trace_conjTranspose,
    conjTranspose_mul, conjTranspose_conjTranspose]

theorem plus_right (X Y Z : Blocks ι A) : t.pair X (Y+Z) = t.pair X Y + t.pair X Z := by
  rw [pair, mul_add, trace_add, map_add]
  rfl

theorem plus_left (X Y Z : Blocks ι A) : t.pair (X+Y) Z = t.pair X Z + t.pair Y Z := by
  rw [t.symm, t.plus_right, t.symm Z X, t.symm Z Y]

theorem minus_right (X Y Z : Blocks ι A) : t.pair X (Y-Z) = t.pair X Y - t.pair X Z := by
  rw [pair, mul_sub, trace_sub, map_sub]
  rfl

theorem minus_left (X Y Z : Blocks ι A) : t.pair (X-Y) Z = t.pair X Z - t.pair Y Z := by
  rw [t.symm, t.minus_right, t.symm Z X, t.symm Z Y]

theorem square_entries (X : Blocks ι A) :
    t.pair X X = ∑ i, ∑ j, t.read (star (X j i) * X j i) := by
  simp only [pair, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, map_sum]

theorem square_nonneg (X : Blocks ι A) : 0 ≤ t.pair X X := by
  rw [t.square_entries]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => t.positive _

theorem square_zero {X : Blocks ι A} (h : t.pair X X ≤ 0) : X = 0 := by
  rw [t.square_entries] at h
  apply Matrix.ext
  intro j i
  apply t.faithful
  apply le_antisymm _ (t.positive _)
  apply le_trans _ h
  exact (Finset.single_le_sum (f := fun k => t.read (star (X k i) * X k i))
    (fun _ _ => t.positive _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, t.read (star (X k l) * X k l))
        (fun _ _ => Finset.sum_nonneg fun _ _ => t.positive _) (Finset.mem_univ i))

/-- The squared sum and difference replace the equality case of
Cauchy-Schwarz. Unit overlap with the same total excludes opposite signs. -/
theorem same_image {X Y J : Blocks ι A} (large : t.pair Y Y ≤ t.pair X X)
    (won : t.pair X X ≤ |t.pair X Y|) (first : t.pair X J = 1) (second : t.pair Y J = 1) :
    X = Y := by
  rcases le_total 0 (t.pair X Y) with pos | neg
  · rw [abs_of_nonneg pos] at won
    apply sub_eq_zero.mp
    apply t.square_zero
    rw [t.minus_left, t.minus_right, t.minus_right, t.symm Y X]
    linarith
  · rw [abs_of_nonpos neg] at won
    have e : X + Y = 0 := by
      apply t.square_zero
      rw [t.plus_left, t.plus_right, t.plus_right, t.symm Y X]
      linarith
    have zero : t.pair (X + Y) J = 0 := by simp [e, pair]
    rw [t.plus_left, first, second] at zero
    norm_num at zero

variable [DecidableEq ι]

theorem external_orthogonal {M : ι → Blocks ι A} (support : Supported M) (a : ι) (E : A) :
    t.pair (M a) (Matrix.diagonal fun _ => E) = 0 := by
  rw [pair, support.adjoint, support.outside_zero, map_zero]

/-- X is the projected mark at the maximal site and Y the proposed successor.
The two projection identities concern only the overlap with G and H.
The residual E in the conserved sum can be any external operator. -/
theorem pair_average {M : ι → Blocks ι A} (support : Supported M) (a : ι)
    (G H Y J : Blocks ι A) (E : A)
    (total : J = G + H + Matrix.diagonal (fun _ => E))
    (normG : t.pair G G = 1) (normH : t.pair H H = 1) (orth : t.pair G H = 0)
    (own : t.pair (M a) G = t.pair (M a) (M a))
    (other : t.pair (M a) H = t.pair (M a) Y)
    (first : t.pair (M a) J = 1) (second : t.pair Y J = 1)
    (large : t.pair Y Y ≤ t.pair (M a) (M a))
    (won : t.pair (M a) (M a) ≤ |t.pair (M a) Y|) :
    M a = Y ∧ t.pair (M a) (M a) = 1/2 ∧ M a + M a = G + H := by
  have eq := t.same_image large won first second
  rw [← eq] at other
  rw [total, t.plus_right, t.plus_right, t.external_orthogonal support, own, other] at first
  have half : t.pair (M a) (M a) = 1/2 := by linarith
  refine ⟨eq,half,sub_eq_zero.mp (t.square_zero ?_)⟩
  simp only [t.minus_left, t.minus_right, t.plus_left, t.plus_right]
  rw [t.symm G (M a), t.symm H (M a), t.symm H G]
  linarith

end Weight
end Distinctions.Observer.Places
