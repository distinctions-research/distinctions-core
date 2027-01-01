module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Entropy balance for a finite reversible source

All entropies use natural logarithms. A permutation of source
positions selects a permutation of matter configurations at each
incoming position. We use pullback coordinates, so the indices
below name the old cells for a given new cell.

All sums are finite. The algebra works for every normalized array.
The information interpretation uses nonnegative arrays, including
those with zero entries and arbitrary initial correlations.
-/

noncomputable section
namespace Distinctions.Observer.EncounterEntropy

open Real

variable {X Y : Type*} [Fintype X] [Fintype Y]

def entropy (p : X → ℝ) := -∑ i, p i * log (p i)

/-- Relative entropy on a strictly positive reference. -/
def divergence (p q : X → ℝ) := ∑ i, p i * log (p i / q i)

def source (p : X → Y → ℝ) (x : X) := ∑ y, p x y
def matter (p : X → Y → ℝ) (y : Y) := ∑ x, p x y
def joint (p : X → Y → ℝ) := ∑ x, entropy (p x)
def conditional (p : X → Y → ℝ) := joint p - entropy (source p)
def mutualInfo (p : X → Y → ℝ) := entropy (matter p) - conditional p

def uniform (X : Type*) [Fintype X] (_ : X) : ℝ := (Fintype.card X : ℝ)⁻¹
def charge (p : X → Y → ℝ) := divergence (source p) (uniform X) + mutualInfo p

def move (σ : Equiv.Perm X) (τ : X → Equiv.Perm Y) (p : X → Y → ℝ) (x : X) (y : Y) :=
  p (σ x) (τ x y)

theorem cross (p q : X → ℝ) (hq : ∀ i, 0 < q i) :
    divergence p q = -entropy p - ∑ i, p i * log (q i) := by
  rw [divergence,entropy,neg_neg,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : p i = 0
  · simp [hp]
  rw [Real.log_div hp (hq i).ne',mul_sub]

theorem concentration [Nonempty X] (p : X → ℝ) (hp : ∑ x, p x = 1) :
    divergence p (uniform X) = log (Fintype.card X) - entropy p := by
  have hc : ∀ i, 0 < uniform X i := by
    intro i
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [cross p _ hc]
  simp only [uniform,Real.log_inv,← Finset.sum_mul,hp]
  ring

variable (σ : Equiv.Perm X) (τ : X → Equiv.Perm Y) (p : X → Y → ℝ)

omit [Fintype X] in
theorem move_source (x : X) : source (move σ τ p) x = source p (σ x) :=
  Equiv.sum_comp (τ x) (p (σ x))

theorem normalized (hp : ∑ x, source p x = 1) : ∑ x, source (move σ τ p) x = 1 := by
  simp only [move_source]
  exact (Equiv.sum_comp σ (source p)).trans hp

theorem move_joint : joint (move σ τ p) = joint p := by
  have h (x : X) : entropy (move σ τ p x) = entropy (p (σ x)) :=
    congrArg Neg.neg (Equiv.sum_comp (τ x) (fun y => p (σ x) y * log (p (σ x) y)))
  simp only [joint,h]
  exact Equiv.sum_comp σ (fun x => entropy (p x))

theorem invariant : conditional (move σ τ p) = conditional p := by
  unfold conditional
  rw [move_joint]
  simp only [entropy,move_source]
  rw [Equiv.sum_comp σ (fun x => source p x * log (source p x))]

theorem balance [Nonempty X] (hp : ∑ x, source p x = 1) :
    entropy (matter (move σ τ p)) - entropy (matter p) =
      charge (move σ τ p) - charge p := by
  unfold charge mutualInfo
  rw [concentration _ (normalized σ τ p hp),concentration _ hp,invariant]
  have hs : entropy (source (move σ τ p)) = entropy (source p) := by
    simp only [entropy,move_source]
    exact congrArg Neg.neg (Equiv.sum_comp σ (fun x => source p x * log (source p x)))
  rw [hs]
  ring

end Distinctions.Observer.EncounterEntropy
