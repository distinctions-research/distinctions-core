module

public import Distinctions.Observer.FirstService

@[expose] public section

/-!
# Recovering both anchors in every pair of frames

Changing the basis of the slice space changes neither the stored
words nor their costs. Compare the anchor columns in the physical
basis of the first history, even for the second logical word.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows
open Matrix FirstCorner FirstDecision FirstPacking FiniteMatrixQuantum Real

variable {N i j : ℕ} {d : ℝ} {U V : ℕ → Write} {u v : Bool → ℂ}

theorem lift_anchor (a : Bool) (hn : 5 ≤ N)
    (h : (U i)ᴴ * U i = 1) (hs : ∀ k, Active N k → U i = change (rot N i k) (U k))
    (ho : ∀ k, Active N k → ∃ x, star x ⬝ᵥ x = (1:ℂ) ∧ Near d (U k *ᵥ x) (a,a))
    (hu : star u ⬝ᵥ u = 1) :
    Anchored (restrict a (U i * frame u)) d := by
  obtain ⟨x,hx,ax⟩ := ho 0 (initial hn).1
  obtain ⟨y,hy,ay⟩ := ho 1 (initial hn).2
  have hf := frame_unit hu
  apply place (a := a) (d := d) (P := rot N i 0) (Q := rot N i 1) (orth h hf.1) (vec_unit hf.2 hx) (vec_unit hf.2 hy)
    (rot_small N i 0) (rot_small N i 1) (rot_anchor N i a)
  · rw [vec_same _ hf.2,hs 0 (initial hn).1]
    exact move_near (P := rot N i 0) (U := U 0) (u := x) (a := (a,a)) (d := d) (rot_unit N i 0) ax
  · rw [vec_same _ hf.2,hs 1 (initial hn).2]
    exact move_near (P := rot N i 1) (U := U 1) (u := y) (a := (a,a)) (d := d) (rot_unit N i 1) ay

theorem coordinate {x : Ket} {a : Word} (h : Near d x a) (b : Word) :
    |‖x b‖ - (if b = a then 1 else 0 : ℝ)| ≤ 4*d := by
  obtain ⟨z,hz,ha⟩ := h
  have he : ‖line a z b‖ = (if b = a then 1 else 0 : ℝ) := by
    by_cases e : b = a <;> simp [line,e,hz]
  rw [← he]
  apply (abs_norm_sub_norm_le _ _).trans
  apply le_trans _ ha
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f := fun i => ‖(x - line a z) i‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ b)

variable {K : Type} [Fintype K] [DecidableEq K] {X : ℕ → Coeff K}
    {E : ℕ → Op (Word × K)} {e : ℝ}

def angle (N i j : ℕ) := |sin (π * (phase N i - phase N j))|

theorem Service.frames (h : Service N e X U V E) (hn : 5 ≤ N)
    (o : Oriented N U V d) (hi : Active N i) (hj : Active N j)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (au : Near d (U i *ᵥ u) oo) (av : Near d (V j *ᵥ v) zz) :
    Aligned (U i * frame u) (V i * frame v) (angle N i j) d := by
  constructor
  · apply lift_anchor true hn (h.left i hi) (fun k => h.shiftL i k hi) _ hu
    intro k hk
    obtain ⟨x,hx,ha,_⟩ := o k hk
    exact ⟨x,hx,ha⟩
  · apply lift_anchor false hn (h.right i hi) (fun k => h.shiftR i k hi) _ hv
    intro k hk
    obtain ⟨x,hx,_,ha⟩ := o k hk
    exact ⟨x,hx,ha⟩
  · rw [first_col]
    simpa [oz,oo] using (abs_le.mp (coordinate au oz)).2
  · rw [first_col]
    have hh := (abs_le.mp (coordinate au oo)).1
    simp only [if_true] at hh
    linarith
  · rw [first_col,h.shiftR i j hi hj]
    obtain ⟨z,hz,hq⟩ := move_near (rot_unit N i j) av
    have ha := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans (hq true))).1
    change - (4*d) ≤ ‖(change (rot N i j) (V j) *ᵥ v) zo‖ - ‖rot N i j true false * z‖ at ha
    rw [norm_mul,hz,mul_one,rot_sine] at ha
    unfold angle
    change - (4*d) ≤ ‖(change (rot N i j) (V j) *ᵥ v) zo‖ - _ at ha
    linarith

end Distinctions.Observer.FirstRows
