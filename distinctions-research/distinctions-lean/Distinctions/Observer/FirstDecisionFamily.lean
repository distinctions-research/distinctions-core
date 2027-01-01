module

public import Distinctions.Observer.FirstDecisionSite
public import Distinctions.Observer.FirstSlice

@[expose] public section

/-!
# One pair of write isometries for all first faults

The column labels of X and Y range over all histories together with
their private slices. Fix the two isometries before choosing a history.
T extracts the desired columns, or a linear combination of them, and D
expresses the output word in the local reset bases for that history.
The decision effect is expressed in the same coordinates.
-/

noncomputable section
namespace Distinctions.Observer.FirstDecision

open FirstCorner Matrix FiniteMatrixQuantum
open scoped ComplexOrder

variable {J : Type} [Fintype J]

theorem change_basis {L : Type} (U V : Matrix Word L ℂ)
    {D : Box} (hd : Dᴴ*D = 1) : (D*U)ᴴ*(D*V) = Uᴴ*V := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ,hd,Matrix.one_mul]

theorem family {X Y : Matrix Word J ℂ} (he : Xᴴ*X = Yᴴ*Y) (ho : Xᴴ*Y = 0) :
    ∃ (r : ℕ) (U V : Matrix Word (Fin r) ℂ) (W : Matrix (Fin r) J ℂ),
      r ≤ 2 ∧ Uᴴ*U = 1 ∧ Vᴴ*V = 1 ∧ Vᴴ*U = 0 ∧ X = V*W ∧ Y = U*W ∧
      Wᴴ*W = Xᴴ*X ∧
      ∀ {K : Type} [Fintype K] [DecidableEq K] (T : Matrix J K ℂ)
        (D : Box) (E : Op (Word × K)) (d e : ℝ),
        Dᴴ*D = 1 → ((X*T)*(X*T)ᴴ).trace = 1 →
        E.PosSemidef → (1-E).PosSemidef →
        (∀ i, loss E (D*(X*T)) i ≤ e) → (∀ i, loss (1-E) (D*(Y*T)) i ≤ e) →
        0 ≤ d → d^2 = 224*e →
        ∃ (s : ℝ) (u : Fin r → ℂ), 1/2 ≤ s ∧ star u ⬝ᵥ u = 1 ∧
          (W*T*(W*T)ᴴ) *ᵥ u = (s : ℂ) • u ∧
          ∃ a b, Opposite a b ∧ Near d ((D*U) *ᵥ u) a ∧ Near d ((D*V) *ᵥ u) b := by
  obtain ⟨V,U,W,hv,hu,hvu,hx,hy,hw⟩ := FirstSlice.factor he ho (Fintype.card_fin X.rank)
  have hr := (FirstSlice.rank_two he ho).2
  refine ⟨_,U,V,W,hr,hu,hv,hvu,hx,hy,hw,?_⟩
  intro K _ _ T D E d e hD hT h hc h₀ h₁ hd hd'
  have ht : (W*T*(W*T)ᴴ).trace = 1 := by
    rw [trace_mul_comm,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Tᴴ,hw,
      ← Matrix.mul_assoc Tᴴ,← conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm]
    exact hT
  haveI : Nonempty (Fin X.rank) := by
    by_contra! hx'
    haveI : IsEmpty (Fin X.rank) := ⟨fun x => hx' ⟨x⟩⟩
    simp [trace] at ht
  have hX : D*(X*T) = D*V*(W*T) := by
    refine (congrArg (fun M : Matrix Word J ℂ => D*(M*T)) hx).trans ?_
    rw [Matrix.mul_assoc V,Matrix.mul_assoc D]
  have hY : D*(Y*T) = D*U*(W*T) := by
    refine (congrArg (fun M : Matrix Word J ℂ => D*(M*T)) hy).trans ?_
    rw [Matrix.mul_assoc U,Matrix.mul_assoc D]
  rw [hX] at h₀
  rw [hY] at h₁
  exact site_alignment ((change_basis U U hD).trans hu) ((change_basis V V hD).trans hv)
    ((change_basis V U hD).trans hvu) ht (by simpa using hr) h hc h₀ h₁ hd hd'

end Distinctions.Observer.FirstDecision
