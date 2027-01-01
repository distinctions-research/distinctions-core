module

public import Distinctions.Observer.FirstSlice

@[expose] public section

/-!
# Reading joint erasure as a Gram identity

A history and a private basis label specify a column of the write.
Trace out the two sites while keeping both history indices free.
Testing only diagonal histories would give fewer matrix entries.
-/

noncomputable section
namespace Distinctions.Observer.FirstSlice

open Matrix

variable {H K : Type}

abbrev Write (H K : Type) := Matrix Pair (H × K) ℂ

def retained (A B : Write H K) (h g : H) : Matrix K K ℂ :=
  Matrix.of fun k l => ∑ i, A i (h,k) * star (B i (g,l))

theorem entry (A B : Write H K) (h g : H) (k l : K) :
    retained A B h g k l = (Bᴴ*A) (g,l) (h,k) := by
  simp only [retained,Matrix.of_apply,Matrix.mul_apply,conjTranspose_apply,mul_comm]

theorem gram {A B : Write H K}
    (he : ∀ h g, retained A A h g = retained B B h g)
    (hz : ∀ h g, retained B A h g = 0) :
    Aᴴ*A = Bᴴ*B ∧ Aᴴ*B = 0 := by
  constructor
  · ext ⟨g,l⟩ ⟨h,k⟩
    rw [← entry,← entry,he]
  · ext ⟨g,l⟩ ⟨h,k⟩
    rw [← entry,hz]
    rfl

theorem common [Fintype H] [Fintype K] {A B : Write H K}
    (he : ∀ h g, retained A A h g = retained B B h g)
    (hz : ∀ h g, retained B A h g = 0) :
    ∃ r : ℕ, r ≤ 2 ∧ ∃ (U V : Matrix Pair (Fin r) ℂ) (W : Matrix (Fin r) (H × K) ℂ),
      Uᴴ*U = 1 ∧ Vᴴ*V = 1 ∧ Uᴴ*V = 0 ∧ A = U*W ∧ B = V*W ∧ Wᴴ*W = Aᴴ*A := by
  obtain ⟨a,b⟩ := gram he hz
  exact ⟨A.rank,(rank_two a b).2,factor a b (Fintype.card_fin _)⟩

end Distinctions.Observer.FirstSlice
