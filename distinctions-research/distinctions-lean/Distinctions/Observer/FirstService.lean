module

public import Distinctions.Observer.FirstCoordinates
public import Distinctions.Observer.FirstOrder
public import Distinctions.Observer.FirstRotation
public import Distinctions.Observer.FirstAnchor

@[expose] public section

/-!
# One first-hit service at a common date

Represent each experiment in the coordinates of its own reset.
An anchored-site hit on any other history can be read in these same
coordinates. The cross-history assumption uses only that site.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows
open Matrix FirstCorner FirstDecision FiniteMatrixQuantum FirstPacking Real
open scoped ComplexOrder

def Active (N i : ℕ) : Prop := i < N ∧ arc i ≤ 1/4

theorem initial {N : ℕ} (hn : 5 ≤ N) : Active N 0 ∧ Active N 1 := by
  unfold Active
  rw [FirstPacking.anchors.1,FirstPacking.anchors.2]
  have h := step_bounds.2
  exact ⟨⟨by omega,by norm_num⟩,by omega,by linarith⟩

variable {K : Type} [Fintype K] [DecidableEq K]

structure Service (N : ℕ) (e : ℝ) (X : ℕ → Coeff K)
    (U V : ℕ → Write) (E : ℕ → Op (Word × K)) : Prop where
  left : ∀ i, Active N i → (U i)ᴴ * U i = 1
  right : ∀ i, Active N i → (V i)ᴴ * V i = 1
  orthogonal : ∀ i, Active N i → (V i)ᴴ * U i = 0
  shiftL : ∀ i j, Active N i → Active N j → U i = change (rot N i j) (U j)
  shiftR : ∀ i j, Active N i → Active N j → V i = change (rot N i j) (V j)
  normalized : ∀ i, Active N i → (X i * (X i)ᴴ).trace = 1
  positive : ∀ i, Active N i → (E i).PosSemidef
  negative : ∀ i, Active N i → (1-E i).PosSemidef
  zero : ∀ i, Active N i → ∀ s, loss (E i) (V i * X i) s ≤ e
  one : ∀ i, Active N i → ∀ s, loss (1-E i) (U i * X i) s ≤ e
  first : ∀ i j, Active N i → Active N j → loss (E i) (V i * X j) false ≤ e
  second : ∀ i j, Active N i → Active N j → loss (1-E i) (U i * X j) false ≤ e

variable {N : ℕ} {X : ℕ → Coeff K} {U V : ℕ → Write}
    {E : ℕ → Op (Word × K)} {e d : ℝ}

theorem Service.flip (h : Service N e X U V E) :
    Service N e X V U (fun i => 1 - E i) := by
  have ho (i : ℕ) (hi : Active N i) : (U i)ᴴ * V i = 0 := by
    simpa using congrArg Matrix.conjTranspose (h.orthogonal i hi)
  refine ⟨h.right,h.left,ho,h.shiftR,h.shiftL,h.normalized,h.negative,
    ?_,h.one,?_,h.second,?_⟩
  · simpa using h.positive
  · simpa using h.zero
  · simpa using h.first

def Oriented (N : ℕ) (U V : ℕ → Write) (d : ℝ) : Prop :=
  ∀ i, Active N i → ∃ u : Bool → ℂ, star u ⬝ᵥ u = 1 ∧
    Near d (U i *ᵥ u) oo ∧ Near d (V i *ᵥ u) zz

theorem Service.choose (h : Service N e X U V E) (hn : 5 ≤ N)
    (hd : 0 ≤ d) (ht : d ≤ 1/1000) (hd' : d^2 = 224*e) :
    Oriented N U V d ∨ Oriented N V U d := by
  have get (i : ℕ) (hi : Active N i) :
      ∃ u : Bool → ℂ, star u ⬝ᵥ u = 1 ∧
       ((Near d (U i *ᵥ u) oo ∧ Near d (V i *ᵥ u) zz) ∨
        (Near d (V i *ᵥ u) oo ∧ Near d (U i *ᵥ u) zz)) := by
    obtain ⟨_,u,_,hu,_,a,b,hab,ha,hb⟩ :=
      site_alignment (h.left i hi) (h.right i hi) (h.orthogonal i hi)
        (h.normalized i hi) (by decide) (h.positive i hi) (h.negative i hi)
        (h.zero i hi) (h.one i hi) hd hd'
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨u,hu,.inr ⟨hb,ha⟩⟩
    · exact ⟨u,hu,.inl ⟨ha,hb⟩⟩
  have h0 := (initial hn).1
  obtain ⟨x,hx,a|b⟩ := get 0 h0
  · left
    intro i hi
    obtain ⟨u,hu,c|f⟩ := get i hi
    · exact ⟨u,hu,c⟩
    · have ho := h.orthogonal i hi
      rw [h.shiftL i 0 hi h0] at ho
      exact False.elim (disagree (a := oo) (U := V i) (V := U 0) (u := u) (v := x)
        (rot_unit N i 0) (rot_diag (N := N) (i := i) (j := 0) hi.2 h0.2 true)
        ht (h.right i hi) hu ho f.1 a.1)
  · right
    intro i hi
    obtain ⟨u,hu,c|f⟩ := get i hi
    · have ho := h.orthogonal i hi
      rw [h.shiftL i 0 hi h0] at ho
      exact False.elim (disagree (a := zz) (U := V i) (V := U 0) (u := u) (v := x)
        (rot_unit N i 0) (rot_diag (N := N) (i := i) (j := 0) hi.2 h0.2 false)
        ht (h.right i hi) hu ho c.2 b.2)
    · exact ⟨u,hu,f⟩

end Distinctions.Observer.FirstRows
