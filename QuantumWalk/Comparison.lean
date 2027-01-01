module

public import WalkMass
public import UniformCount
public import Distance

@[expose] public section

/-!
# Observing the walk

An observation can be instantaneous, a uniformly random time in [0,T],
or the infinite-time Cesàro law. These are definitions of actual probabilities
from the matrix exponential. The last limit exists by average_tendsto.
-/

open Equiv Finset Filter Topology
open scoped Nat
noncomputable section
namespace ShuffleWalk

inductive Observation where
  | instant (t : ℝ)
  | interval (T : ℝ) (hT : 0 < T)
  | limit

variable {A : Type*} [Fintype A] [DecidableEq A]

def kernel (f : Multiset ℕ → ℝ) (g : Perm A) : ℝ := f g.cycleType

def law (f : Multiset ℕ → ℝ) (o : Observation) (g : Perm A) : ℝ :=
  match o with
  | .instant t => ‖amp (kernel f) t g‖ ^ 2
  | .interval T _ => avgProb (kernel f) T g
  | .limit => limitProb (kernel f) g

theorem law_limit (f : Multiset ℕ → ℝ) (g : Perm A) :
    Tendsto (fun T : ℝ => avgProb (kernel f) T g) atTop (𝓝 (law f .limit g)) :=
  average_tendsto (kernel f) (kernel_symm f) g

theorem law_sum (f : Multiset ℕ → ℝ) (o : Observation) :
    ∑ g : Perm A, law f o g = 1 := by
  cases o with
  | instant t => exact amp_normalized (kernel f) (kernel_symm f) t
  | interval T hT => exact average_normalized (kernel f) (kernel_symm f) hT
  | limit => exact limiting_normalized (kernel f) (kernel_symm f)

theorem law_nonneg (f : Multiset ℕ → ℝ) (o : Observation) (g : Perm A) :
    0 ≤ law f o g := by
  cases o with
  | instant t => exact sq_nonneg _
  | interval T hT => exact average_nonneg (kernel f) hT g
  | limit => exact limiting_nonneg (kernel f) (kernel_symm f) g

/-- The support bound holds with the very same event at every time and
for every real cycle-type kernel. No property of a spectrum is assumed. -/
theorem walk_long (f : Multiset ℕ → ℝ) (o : Observation) (K : ℕ) :
    ∑ g ∈ (short K A)ᶜ, law f o g ≤ tail (Fintype.card A) (K+1) := by
  have h (t : ℝ) : ∑ g ∈ (short K A)ᶜ, ‖amp (kernel f) t g‖ ^ 2 ≤
      tail (Fintype.card A) (K+1) :=
    long_bound _ (amp_central (kernel f) (kernel_central f) t)
      (amp_orthogonal (kernel f) (kernel_central f) (kernel_symm f) t) K
  cases o with
  | instant t => exact h t
  | interval T hT => exact average_bound (kernel f) _ h hT
  | limit => exact limiting_bound (kernel f) (kernel_symm f) _ h

theorem uniform_event (s : Finset (Perm A)) :
    ∑ g ∈ s, uniform (Perm A) g = (s.card : ℝ) / (Fintype.card A)! := by
  unfold uniform
  rw [sum_const, nsmul_eq_mul, Fintype.card_perm, ← mul_div_assoc, mul_one]

theorem uniform_short (K : ℕ) (hn : 0 < Fintype.card A) :
    ∑ g ∈ short K A, uniform (Perm A) g ≤ (K : ℝ) / Fintype.card A := by
  rw [uniform_event]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr hn)).mpr
  exact_mod_cast short_bound K A

/-- Any law dominated by d times the uniform law can be used as the
comparison. Its total mass is one, so a deficit on one event suffices. -/
theorem comparison (f : Multiset ℕ → ℝ) (o : Observation)
    (q : Perm A → ℝ) (hq : ∑ g, q g = 1) (d : ℝ) (hd : 0 ≤ d)
    (hdom : ∀ g, q g ≤ d * uniform (Perm A) g)
    (K : ℕ) {E B : ℝ} (hE : tail (Fintype.card A) (K+1) ≤ E)
    (hB : ∑ g ∈ short K A, uniform (Perm A) g ≤ B) :
    1 - E - d * B ≤ tv (law f o) q := by
  have u : ∑ g ∈ short K A, q g ≤ d * B := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hB hd)
    rw [mul_sum]
    exact sum_le_sum fun g _ => hdom g
  have h := ((short K A).sum_add_sum_compl (law f o)).trans (law_sum f o)
  have w := (walk_long f o K).trans hE
  apply le_trans _ (tv_event _ _ (law_sum f o) hq (short K A))
  linarith only [h, w, u]

/-- Finite-n form valid for any chosen cutoff, even before the two
errors are small. -/
theorem comparison_uniform (f : Multiset ℕ → ℝ) (o : Observation) (K : ℕ) :
    1 - tail (Fintype.card A) (K+1) -
      (∑ g ∈ short K A, uniform (Perm A) g) ≤ tv (law f o) (uniform (Perm A)) := by
  simpa only [one_mul] using comparison f o (uniform (Perm A)) (uniform_sum _) 1
    zero_le_one (fun g => le_of_eq (one_mul _).symm) K le_rfl le_rfl

end ShuffleWalk
