module

public import Distinctions.Observer.FormationConfidence

@[expose] public section

/-!
# Placing the ancillary pair next to the laboratory spins

Index each laboratory by its two spins and its half of the resource.
The Bell matrix is unnormalized. Its contraction against the same
unnormalized pair contributes the square of the resource dimension.
Contracting the identity contributes just one factor.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange.ResourcePair

open Matrix
open scoped ComplexOrder Kronecker

def tens {K : Type} (E : Op) (G : Matrix (K × K) (K × K) ℂ) : Test K :=
  Matrix.of fun i j => E (i.1.1,i.2.1) (j.1.1,j.2.1) * G (i.1.2,i.2.2) (j.1.2,j.2.2)

def bell (K : Type) [DecidableEq K] : Matrix (K × K) (K × K) ℂ :=
  Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then 1 else 0

variable {K : Type} [Fintype K]

theorem tens_pos {E : Op} {G : Matrix (K × K) (K × K) ℂ}
    (he : E.PosSemidef) (hg : G.PosSemidef) : (tens E G).PosSemidef :=
  (Physics.psd_tensor he hg).submatrix fun i : Labs K => ((i.1.1,i.2.1),(i.1.2,i.2.2))

variable [DecidableEq K]

theorem block_bell (E : Op) :
    block (tens E (bell K)) = ((Fintype.card K : ℂ)^2) • E := by
  rw [contract]
  ext i j
  simp [Matrix.sum_apply,entries,tens,atPair,bell,sq,mul_assoc]

theorem block_one (E : Op) :
    block (tens E (1 : Matrix (K × K) (K × K) ℂ)) = (Fintype.card K : ℂ) • E := by
  rw [contract]
  ext i j
  simp [Matrix.sum_apply,entries,tens,atPair,Matrix.one_apply]

end Distinctions.Observer.FormationExchange.ResourcePair
