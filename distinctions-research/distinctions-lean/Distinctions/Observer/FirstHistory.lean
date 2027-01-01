module

public import Distinctions.Observer.FirstFrames

@[expose] public section

/-!
# From one common decision to a row test

Use coordinates in which the first history's reset at the second
site is zero. For the second history use only a replacement at the
first site, whose reset is fixed throughout. Thus all the branch
vectors below really do face the same effect.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows
open Matrix FirstCorner FirstDecision FiniteMatrixQuantum Real
open scoped ComplexOrder

abbrev Write := Matrix Word Bool ℂ
def restrict (a : Bool) (U : Write) : Mat := Matrix.of fun i j => U (a,i) j

theorem compression (U V : Write) (G : Mat) (i j : Bool) :
    (U * G * Vᴴ) (true,i) (false,j) =
    (restrict true U * G * (restrict false V)ᴴ) i j := by
  simp only [mul_apply,conjTranspose_apply,restrict,of_apply]

variable {K : Type} [Fintype K] [DecidableEq K]

/-- X contains the coefficient rows for a zero at the first history
in the second history's basis. Y uses the opposite assignment. -/
structure Trial (X Y : Coeff K) (U V : Write) (E : Op (Word × K)) (e : ℝ) : Prop where
  left : Uᴴ*U = 1
  right : Vᴴ*V = 1
  unitX : (X*Xᴴ).trace = 1
  unitY : (Y*Yᴴ).trace = 1
  effect : E.PosSemidef
  other : (1-E).PosSemidef
  zero : ∀ s, loss E (V*X) s ≤ e
  one : loss (1-E) (U*Y) false ≤ e

variable {X Y : Coeff K} {U V : Write} {E : Op (Word × K)} {e d : ℝ}

theorem Trial.comparison (h : Trial X Y U V E e) (s i : Bool) :
    ‖probe (U * (Y*Xᴴ) * Vᴴ) (reset s i) (A true)‖ ≤ 2 * √e := by
  have hp := first_hit h.effect h.other
    (branch_unit (normalize h.right h.unitX) s i)
    (branch_unit (normalize h.left h.unitY) false true)
    ((branch_loss h.effect _ s i).trans (h.zero s))
    ((branch_loss h.other _ false true).trans h.one)
  simpa only [conjTranspose_mul,Matrix.mul_assoc,reset,Bool.false_eq_true,if_false]
    using hp

theorem Trial.row (h : Trial X Y U V E e) (i : Bool) :
    ‖(restrict true U * (Y*Xᴴ) * (restrict false V)ᴴ) false i‖ ≤ 2 * √e := by
  have hc := h.comparison true i
  change ‖probe _ (B i) (A true)‖ ≤ _ at hc
  rwa [ba,compression] at hc

theorem Trial.sum (h : Trial X Y U V E e) :
    ‖(restrict true U * (Y*Xᴴ) * (restrict false V)ᴴ).trace‖ ≤ 2 * √e := by
  have hc := h.comparison false false
  change ‖probe _ (A false) (A true)‖ ≤ _ at hc
  rw [aa,compression,compression] at hc
  simpa only [trace,diag_apply,Fintype.sum_bool,add_comm] using hc

/-- The first columns use the dominant directions. The right column
has the second history's reset in the first history's coordinates. -/
structure Aligned (U V : Write) (s d : ℝ) : Prop where
  left : Anchored (restrict true U) d
  right : Anchored (restrict false V) d
  small : ‖U oz false‖ ≤ 4*d
  main : 1 - 4*d ≤ ‖U oo false‖
  angle : s - 4*d ≤ ‖V zo false‖

theorem Trial.test (h : Trial X Y U V E e) (he : 2*√e ≤ d)
    (hd : d ≤ 1/1000) {s : ℝ} (f : Aligned U V s d) :
    Test (restrict true U) (Y*Xᴴ) (restrict false V) d :=
  ⟨fun i j => entry h.left (true,i) j, fun i j => entry h.right (false,i) j,
   cross_small h.unitX h.unitY, f.left.lower hd, f.right.lower hd, f.small,
   fun j => (h.row j).trans he⟩

theorem ordered_pair {U' V' : Write} {E' : Op (Word × K)} {W : Mat}
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hw : Wᴴ*W = 1)
    (h : Trial X Y U V E e) (g : Trial Y X U' V' E' e)
    (hf : Aligned U V s d) (hg : Aligned U' V' s d)
    (he : 2*√e ≤ d) (hd : d ≤ 1/1000) :
    ‖(W * (Y*Xᴴ)).trace‖ * s ≤ 250*d := by
  have h₀ : 0 ≤ d := le_trans (by positivity) he
  have hr : (Y*Xᴴ)ᴴ = X*Yᴴ := by simp
  exact overlap (h.test he hd hf) (by rw [hr]; exact g.test he hd hg)
    h₀ hd (entry hw) (h.sum.trans he) hf.main hf.angle hs hs'

end Distinctions.Observer.FirstRows
