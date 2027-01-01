module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting unit vectors in a small space

The squared overlaps of a family cannot be too small if all its vectors
fit into a low-dimensional subspace. The trace bound below works even
when the family or the ambient basis is empty.
-/

noncomputable section
namespace Distinctions.Observer.FrameBudget

open scoped RealInnerProductSpace
open Finset Module

variable {A B : Type}

/-- The squared entry sums for the two Gram matrices agree. -/
theorem gram_exchange (s : Finset A) (t : Finset B) (f : A → B → ℝ) :
    (∑ j ∈ t, ∑ k ∈ t, (∑ i ∈ s, f i j * f i k)^2) =
      ∑ i ∈ s, ∑ l ∈ s, (∑ j ∈ t, f i j * f l j)^2 := by
  simp only [sq, sum_mul_sum]
  have swap (g : B → B → A → A → ℝ) :
      (∑ j ∈ t, ∑ k ∈ t, ∑ i ∈ s, ∑ l ∈ s, g j k i l) =
        ∑ i ∈ s, ∑ l ∈ s, ∑ j ∈ t, ∑ k ∈ t, g j k i l := by
    rw [show (∑ j ∈ t, ∑ k ∈ t, ∑ i ∈ s, ∑ l ∈ s, g j k i l) =
        ∑ j ∈ t, ∑ i ∈ s, ∑ k ∈ t, ∑ l ∈ s, g j k i l from
          sum_congr rfl (fun _ _ => sum_comm), sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s := s) (t := t)]
    exact sum_congr rfl (fun _ _ => sum_comm)
  rw [swap (fun j k i l => f i j * f i k * (f l j * f l k))]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem trace_bound (s : Finset A) (t : Finset B) (f : A → B → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, f i j * f i j)^2 ≤
      t.card * ∑ i ∈ s, ∑ l ∈ s, (∑ j ∈ t, f i j * f l j)^2 := by
  rw [sum_comm, ← gram_exchange]
  have h := sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ)) (fun j => ∑ i ∈ s, f i j * f i j)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj =>
    single_le_sum (f := fun k => (∑ i ∈ s, f i j * f i k)^2)
      (fun k _ => sq_nonneg _) hj) (Nat.cast_nonneg _))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The real Welch bound in an arbitrary space of finite dimension. -/
theorem welch (s : Finset A) (v : A → E) (hv : ∀ i ∈ s, ⟪v i,v i⟫ = 1) :
    (s.card : ℝ)^2 ≤ finrank ℝ E * ∑ i ∈ s, ∑ l ∈ s, ⟪v i,v l⟫^2 := by
  let b := stdOrthonormalBasis ℝ E
  let f (i : A) (j : Fin (finrank ℝ E)) := ⟪b j,v i⟫
  have h (i l : A) : (∑ j, f i j * f l j) = ⟪v i,v l⟫ := by
    rw [← b.sum_inner_mul_inner (v i) (v l)]
    apply sum_congr rfl
    intro j _
    unfold f
    rw [real_inner_comm (v i)]
  have he := trace_bound s univ f
  simp_rw [h] at he
  rw [sum_congr rfl hv] at he
  simpa using he

/-- Only vectors in the finite family have to live in the common space. -/
theorem in_subspace (s : Finset A) (v : A → E) (hv : ∀ i ∈ s, ⟪v i,v i⟫ = 1)
    (V : Submodule ℝ E) (hm : ∀ i ∈ s, v i ∈ V) :
    (s.card : ℝ)^2 ≤ finrank ℝ V * ∑ i ∈ s, ∑ l ∈ s, ⟪v i,v l⟫^2 := by
  classical
  let w : A → V := fun i => if h : i ∈ s then ⟨v i,hm i h⟩ else 0
  have h (i) (hi : i ∈ s) (l) (hl : l ∈ s) : ⟪w i,w l⟫ = ⟪v i,v l⟫ := by
    simp [w,hi,hl]
  have he := welch s w (fun i hi => (h i hi i hi).trans (hv i hi))
  refine he.trans_eq ?_
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun l hl => ?_
  rw [h i hi l hl]

end Distinctions.Observer.FrameBudget
