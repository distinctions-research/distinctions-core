module

public import Lifetime

@[expose] public section

/-!
# The cost of odd cardinality in a uniform classical pending ensemble

At one uniformly sampled pending label x the signed exit bias is B x / s.
Reversal preserves counting mass. For the endpoint law with continuation
probability (1 - mean(B x * B (R x)) / s²) / 2, the bound below gives
at most 1 - 1/(2n) on n odd labels when s > 0. The law itself is an input.
The proof also works with integer multiplicities of labels.
-/
namespace OddPending
open Seed

variable {V : Type}

def mark (a : Int) : Int := if 0 < a then 1 else 0

theorem split_sign (a b : Int) (neg : ¬ 0 ≤ a*b) :
    mark a + mark b = 1 := by
  unfold mark
  split <;> split
  · exact False.elim (neg (Int.mul_nonneg (by omega) (by omega)))
  · rfl
  · rfl
  · exact False.elim (neg (Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)))

/-- If every product were negative, reversal would interchange the positive
and negative classes, forcing their cardinalities to be equal. -/
theorem same_side (xs : List V) (R : V → V) (B : V → Int)
    (preserves : ∀ f : V → Int, S xs (fun x => f (R x)) = S xs f)
    (odd : xs.length % 2 = 1) : ∃ x ∈ xs, 0 ≤ B x * B (R x) := by
  apply Classical.byContradiction
  intro none
  let f : V → Int := fun x => mark (B x)
  let g := fun x => f x + f (R x)
  have eq : ∀ x ∈ xs, g x = 1 := fun x hx =>
    split_sign _ _ (fun h => none ⟨x,hx,h⟩)
  have e : S xs g = S xs (fun _ => 1) :=
    Int.le_antisymm (sum_le xs fun x hx => by rw [eq x hx]; exact Int.le_refl _)
      (sum_le xs fun x hx => by rw [eq x hx]; exact Int.le_refl _)
  unfold g at e
  rw [sum_add, preserves f, sum_const, Int.mul_one] at e
  omega

theorem product_floor {a b s : Int} (u : -s ≤ a ∧ a ≤ s)
    (v : -s ≤ b ∧ b ≤ s) : -sq s ≤ a*b := by
  have h := Int.mul_nonneg (show 0 ≤ s+a by omega) (show 0 ≤ s+b by omega)
  have k := Int.mul_nonneg (show 0 ≤ s-a by omega) (show 0 ≤ s-b by omega)
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul] at h k
  unfold sq
  omega

theorem one_loss (xs : List V) (f : V → Int) (b : Int)
    (floor : ∀ x, -b ≤ f x) (some : ∃ x ∈ xs, 0 ≤ f x) :
    -(xs.length : Int)*b + b ≤ S xs f := by
  induction xs with
  | nil => simp at some
  | cons x xs ih =>
    rw [List.length_cons, Int.natCast_succ, Int.neg_mul, Int.add_mul, Int.one_mul, sum_cons]
    obtain ⟨y,hy,pos⟩ := some
    rcases List.mem_cons.mp hy with rfl | tail
    · have rest := sum_le xs (f := fun _ => -b) (g := f) (fun z _ => floor z)
      rw [sum_const, Int.mul_neg] at rest
      omega
    · have rest := ih ⟨y,tail,pos⟩
      rw [Int.neg_mul] at rest
      have first := floor x
      omega

theorem odd_bound (xs : List V) (R : V → V) (B : V → Int) (s : Int)
    (preserves : ∀ f : V → Int, S xs (fun x => f (R x)) = S xs f)
    (odd : xs.length % 2 = 1) (band : ∀ x, -s ≤ B x ∧ B x ≤ s) :
    -(xs.length : Int)*sq s + sq s ≤ pair xs B (fun x => B (R x)) :=
  one_loss xs (fun x => B x * B (R x)) (sq s)
    (fun x => product_floor (band x) (band (R x))) (same_side xs R B preserves odd)

end OddPending
