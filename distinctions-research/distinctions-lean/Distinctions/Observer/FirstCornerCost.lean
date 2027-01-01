module

public import Distinctions.Observer.FirstCornerBounds

@[expose] public section

/-!
# Why the last diagonal needs three products

The saturated cross matrix bounds every available product, including
a clean visit on either side. Pairing it with a proposed decomposition
of the last diagonal forces the sum of coefficient magnitudes to be
at least three.
-/

noncomputable section
namespace Distinctions.Observer.FirstCorner

open Matrix Finset

def Filter (P : Box) : Prop := P = 1 ∨ (∃ i, P = A i) ∨ ∃ i, P = B i

private theorem clean (i : Bool) :
    ‖probe witness 1 (A i)‖ ≤ 1 ∧ ‖probe witness (A i) 1‖ ≤ 1 ∧
    ‖probe witness 1 (B i)‖ ≤ 1 ∧ ‖probe witness (B i) 1‖ ≤ 1 := by
  cases i <;>
    norm_num [probe,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,trace,mul_apply,
      Fintype.sum_prod_type,Fintype.sum_bool,A,B,witness,zz,zo,oz,oo,
      ← Complex.ofReal_one,← Complex.ofReal_ofNat,
      ← Complex.ofReal_neg,← Complex.ofReal_add,Complex.norm_real]

theorem witness_test {P Q : Box} (hp : Filter P) (hq : Filter Q) :
    ‖probe witness P Q‖ ≤ 1 := by
  rcases hp with rfl|⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases hq with rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · norm_num [probe,trace,Fintype.sum_prod_type,Fintype.sum_bool,witness,zz,zo,oz,oo,
      ← Complex.ofReal_one,← Complex.ofReal_ofNat,
      ← Complex.ofReal_neg,← Complex.ofReal_add,Complex.norm_real]
  · exact (clean j).1
  · exact (clean j).2.2.1
  · exact (clean i).2.1
  · exact (sharp.1 i j).1
  · exact (sharp.1 i j).2.2.1
  · exact (clean i).2.2.2
  · exact (sharp.1 i j).2.2.2
  · exact (sharp.1 i j).2.1

theorem price {I : Type} [Fintype I] (P Q : I → Box) (c : I → ℂ)
    (hp : ∀ i, Filter (P i)) (hq : ∀ i, Filter (Q i))
    (h : ∀ M : Box, M oo oo = ∑ i, c i * probe M (P i) (Q i)) :
    3 ≤ ∑ i, ‖c i‖ := by
  rw [← sharp.2.2,h witness]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (witness_test (hp i) (hq i))

theorem terms {I : Type} [Fintype I] (P Q : I → Box) (c : I → ℂ)
    (hp : ∀ i, Filter (P i)) (hq : ∀ i, Filter (Q i)) (hc : ∀ i, ‖c i‖ ≤ 1)
    (h : ∀ M : Box, M oo oo = ∑ i, c i * probe M (P i) (Q i)) :
    3 ≤ Fintype.card I := by
  have he : (3:ℝ) ≤ ∑ _i : I, (1:ℝ) :=
    (price P Q c hp hq h).trans (sum_le_sum fun i _ => hc i)
  simp only [sum_const, card_univ,nsmul_eq_mul,mul_one] at he
  exact_mod_cast he

end Distinctions.Observer.FirstCorner
