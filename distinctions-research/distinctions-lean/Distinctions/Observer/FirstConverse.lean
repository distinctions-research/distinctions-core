module

public import Distinctions.Observer.FirstHistory
public import Distinctions.Observer.FirstPackingHorizon

@[expose] public section

/-!
# A conditional dimension converse for one surprise

Each date may have its own program states. The two orderings of
each pair use the same coefficient matrices with their roles
exchanged. Both records are checked against a common decision within
each ordered comparison. The change of basis preserves the inner
product of the original programs.

FirstReplacement derives these frames from the joint privacy and
error conditions, allowing a different support at each date.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows

open Matrix FirstPacking FirstCorner FiniteMatrixQuantum Real

def PairData (z : ℂ) (s e d : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K)
    (X Y : Coeff K) (U V U' V' : Write) (E E' : Op (Word × K)) (W : Mat),
    Wᴴ * W = 1 ∧ z = (W * (Y*Xᴴ)).trace ∧
    Trial X Y U V E e ∧ Trial Y X U' V' E' e ∧
    Aligned U V s d ∧ Aligned U' V' s d

def Framed (I : Type) [Fintype I] (T : ℕ) (ε : ℝ) : Prop :=
  ∀ N : ℕ, 5 ≤ N → N ≤ T →
    ∃ p : ℕ → I → ℂ, (∀ i < N, star (p i) ⬝ᵥ p i = (1:ℂ)) ∧
      ∀ i < N, ∀ j < N, arc i ≤ 1/4 → arc j ≤ 1/4 → i ≠ j →
        PairData (star (p i) ⬝ᵥ p j) |sin (π * (phase N i - phase N j))|
          (4*ε) (4*√(56*ε))

variable {I : Type} [Fintype I] {T : ℕ} {ε : ℝ}

theorem Framed.tested (h : Framed I T ε) (he : 0 ≤ ε) (hu : ε ≤ 1/896000000) :
    Tested I T (4*√(56*ε)) := by
  have hd : 4*√(56*ε) ≤ 1/1000 := by
    nlinarith [sq_sqrt (by positivity : 0 ≤ 56*ε)]
  have hs : 2*√(4*ε) ≤ 4*√(56*ε) := by
    have hh := Real.sqrt_le_sqrt (show 4*ε ≤ 56*ε by linarith)
    linarith [Real.sqrt_nonneg (4*ε)]
  intro N hn ht
  obtain ⟨p,hp,hq⟩ := h N hn ht
  refine ⟨p,hp,?_⟩
  intro i hi j hj ai aj ne
  obtain ⟨K,_,_,X,Y,U,V,U',V',E,E',W,hw,heq,f,g,a,b⟩ := hq i hi j hj ai aj ne
  rw [heq]
  exact (ordered_pair (abs_nonneg _) (abs_sin_le_one _) hw f g a b hs hd).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem converse [Nonempty I] (h : Framed I T ε) (he : 0 < ε)
    (hu : ε ≤ 1/896000000) :
    min (T:ℝ) (1 / √ε) / 756000 ≤ Fintype.card I :=
  horizon he (h.tested he.le hu)

theorem exact_service (h : Framed I T 0) : T / 5 ≤ Fintype.card I := by
  apply exact_horizon
  simpa using h.tested le_rfl (by norm_num)

end Distinctions.Observer.FirstRows
