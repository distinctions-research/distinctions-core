module

public import Evolution
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-!
# Total variation and the class kernel

For normalized laws the difference of the probabilities of any single event
is at most half the sum of the absolute pointwise discrepancies. For two
probability laws this is at most one. On the symmetric group every real
function of cycle type also satisfies both hypotheses of the evolution lemmas.
-/

noncomputable section
namespace ShuffleWalk

section Distance

variable {G : Type*} [Fintype G]

/-- Total variation distance with the half-ℓ¹ convention. -/
def tv (p q : G → ℝ) : ℝ := (∑ g, |p g - q g|) / 2

/-- Equal mass on each point. -/
def uniform (G : Type*) [Fintype G] : G → ℝ := fun _ => 1 / (Fintype.card G : ℝ)

theorem uniform_sum (G : Type*) [Fintype G] [Nonempty G] :
    ∑ g : G, uniform G g = 1 := by
  simp [uniform, Fintype.card_ne_zero]

theorem uniform_nonneg (G : Type*) [Fintype G] (g : G) : 0 ≤ uniform G g :=
  div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- Count the discrepancy on the event and its opposite on the complement. -/
theorem tv_event (p q : G → ℝ) (hp : ∑ g, p g = 1) (hq : ∑ g, q g = 1) (s : Finset G) :
    (∑ g ∈ s, p g) - (∑ g ∈ s, q g) ≤ tv p q := by
  classical
  have h₁ : (∑ g ∈ s, p g) - (∑ g ∈ s, q g) ≤ ∑ g ∈ s, |p g - q g| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun _ _ => le_abs_self _
  have h₂ : (∑ g ∈ sᶜ, q g) - (∑ g ∈ sᶜ, p g) ≤ ∑ g ∈ sᶜ, |p g - q g| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun g _ => (le_abs_self _).trans_eq (abs_sub_comm (q g) (p g))
  rw [tv, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← Finset.sum_add_sum_compl s]
  linarith only [h₁, h₂, (s.sum_add_sum_compl p).trans hp, (s.sum_add_sum_compl q).trans hq]

theorem tv_le_one (p q : G → ℝ) (hp : ∑ g, p g = 1) (hq : ∑ g, q g = 1)
    (hnp : ∀ g, 0 ≤ p g) (hnq : ∀ g, 0 ≤ q g) : tv p q ≤ 1 := by
  have h : (∑ g, |p g - q g|) ≤ ∑ g, (p g + q g) := by
    refine Finset.sum_le_sum fun g _ => ?_
    simpa only [abs_of_nonneg (hnp g), abs_of_nonneg (hnq g)] using abs_sub (p g) (q g)
  rw [Finset.sum_add_distrib, hp, hq] at h
  rw [tv, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  simpa only [one_add_one_eq_two, one_mul] using h

end Distance

section Kernel

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem kernel_central (f : Multiset ℕ → ℝ) (x y : Equiv.Perm A) :
    f (x * y * x⁻¹).cycleType = f y.cycleType :=
  congrArg f Equiv.Perm.cycleType_conj

theorem kernel_symm (f : Multiset ℕ → ℝ) (x : Equiv.Perm A) :
    f x⁻¹.cycleType = f x.cycleType :=
  congrArg f (Equiv.Perm.cycleType_inv x)

end Kernel

end ShuffleWalk
