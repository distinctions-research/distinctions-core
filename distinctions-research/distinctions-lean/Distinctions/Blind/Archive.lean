module

public import Distinctions.Blind.Fiber

@[expose] public section

/-!
# Independently repeated blind records

The archive amplitudes are indexed by complete words on each wing.
Both reduced matrices and the complex overlap factorize exactly.
-/
noncomputable section
namespace Distinctions.Blind
open Matrix FiniteMatrixQuantum

variable {ι κ τ : Type}

def copies (L : ℕ) (A : Matrix ι κ ℂ) : Matrix (Fin L → ι) (Fin L → κ) ℂ :=
  of fun i j => ∏ a, A (i a) (j a)

theorem copies_star (L : ℕ) (A : Matrix ι κ ℂ) :
    (copies L A)ᴴ = copies L Aᴴ := by
  ext i j
  simp [copies,Complex.star_def]

theorem copies_mul [Fintype κ] (L : ℕ) (A : Matrix ι κ ℂ) (B : Matrix κ τ ℂ) :
    copies L A * copies L B = copies L (A * B) := by
  ext i j
  simp only [copies, of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ:=fun _ : Fin L => κ) (fun a b => A (i a) b * B b (j a))).symm

theorem copies_trace [Fintype ι] (L : ℕ) (A : Op ι) :
    trace (copies L A) = trace A ^ L := by
  have h := Fintype.prod_sum (κ:=fun _ : Fin L => ι) (fun _ i => A i i)
  simpa [copies,trace] using h.symm

variable [Fintype ι] [Fintype κ]

theorem copies_overlap (L : ℕ) (A B : Matrix ι κ ℂ) :
    trace ((copies L A)ᴴ * copies L B) = trace (Aᴴ * B) ^ L := by
  rw [copies_star,copies_mul,copies_trace]

theorem copies_marginals (L : ℕ) (A : Matrix ι κ ℂ) :
    partialTrace (joint (copies L A)) = copies L (A * Aᴴ) ∧
    second (joint (copies L A)) = (copies L (Aᴴ * A))ᵀ := by
  rw [first_joint,second_joint,copies_star,copies_mul,copies_mul]
  exact ⟨rfl,rfl⟩

theorem copies_density (L : ℕ) {A : Matrix ι κ ℂ} (ht : trace (A * Aᴴ) = 1) :
    Density (joint (copies L A)) := by
  apply joint_density
  rw [copies_star,copies_mul,copies_trace,ht,one_pow]

end Distinctions.Blind
