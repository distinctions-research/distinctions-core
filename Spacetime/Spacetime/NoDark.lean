module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# No eigenmode can hide from the terminal detector

Write the padded mode x so that x (j+1) is the amplitude at physical
history index j. The two exterior values x 0 and x (D+2) vanish.
In the real gauge the local mode equation reads
  μ x (j+1) = g (x j − x (j+2)) − (γ/2) [j=D] x (j+1).
The flux at the two exterior cuts vanishes. A nonnegative real part
would force zero terminal amplitude, and hence zero amplitude everywhere.
-/

noncomputable section
namespace ReturnTime

def pairing (x y : ℂ) : ℝ := x.re*y.re+x.im*y.im

def mode (g γ : ℝ) (D : ℕ) (μ : ℂ) (x : ℕ → ℂ) : Prop :=
  ∀ j ≤ D, μ * x (j+1) =
    (g : ℂ) * (x j - x (j+2)) - (↑(if j = D then γ/2 else 0) : ℂ) * x (j+1)

def current (g : ℝ) (x : ℕ → ℂ) (j : ℕ) : ℝ := g * pairing (x j) (x (j+1))

variable {g γ : ℝ} {D : ℕ} {μ : ℂ} {x : ℕ → ℂ}

theorem mode_balance (h : mode g γ D μ x) (j : ℕ) (hj : j ≤ D) :
    μ.re * Complex.normSq (x (j+1)) =
    current g x j - current g x (j+1) -
    (if j = D then γ/2 else 0) * Complex.normSq (x (j+1)) := by
  have e := congrArg (fun z => pairing z (x (j+1))) (h j hj)
  simp only [pairing, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im] at e
  simp only [current, pairing, Complex.normSq_apply]
  linarith only [e]

theorem nonpos_current (h : mode g γ D μ x) (h0 : x 0 = 0) (hμ : 0 ≤ μ.re)
    (j : ℕ) (hj : j ≤ D) : current g x j ≤ 0 := by
  induction j with
  | zero => simp [current, h0, pairing]
  | succ j ih =>
    have e := mode_balance h j (by omega)
    rw [ite_eq_right (show j ≠ D by omega)] at e
    have hn := mul_nonneg hμ (Complex.normSq_nonneg (x (j+1)))
    linarith [ih (by omega)]

theorem dark_endpoint (h : mode g γ D μ x) (h0 : x 0 = 0)
    (hT : x (D+2) = 0) (hc : 0 < γ) (hμ : 0 ≤ μ.re) : x (D+1) = 0 := by
  have e := mode_balance h D le_rfl
  have eT : current g x (D+1) = 0 := by simp [current, hT, pairing]
  rw [eT, ite_eq_left rfl] at e
  have hn := mul_nonneg hμ (Complex.normSq_nonneg (x (D+1)))
  by_contra hne
  have hp : 0 < Complex.normSq (x (D+1)) :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (mt Complex.normSq_eq_zero.mp hne))
  have hb := mul_pos (half_pos hc) hp
  linarith only [e, hn, hb, nonpos_current h h0 hμ D le_rfl]

theorem propagate_zero (h : mode g γ D μ x) (hg : 0 < g) (hT : x (D+2) = 0)
    (hd : x (D+1) = 0) (j : ℕ) (hj : j ≤ D) : x (j+1) = 0 ∧ x (j+2) = 0 := by
  refine Nat.decreasingInduction (motive := fun n _ => x (n+1) = 0 ∧ x (n+2) = 0)
    ?_ ⟨hd,hT⟩ hj
  intro k hk ih
  rcases ih with ⟨hprev,hnext⟩
  have e := h (k+1) hk
  rw [hprev, hnext, mul_zero, mul_zero, sub_zero, sub_zero] at e
  exact ⟨(mul_eq_zero.mp e.symm).resolve_left (by simp [hg.ne']),hprev⟩

theorem mode_stable (h : mode g γ D μ x) (hg : 0 < g) (hc : 0 < γ)
    (h0 : x 0 = 0) (hT : x (D+2) = 0) (hLive : ∃ j ≤ D, x (j+1) ≠ 0) :
    μ.re < 0 := by
  by_contra! hμ
  obtain ⟨j,hj,hn⟩ := hLive
  exact hn (propagate_zero h hg hT (dark_endpoint h h0 hT hc hμ) j hj).1

end ReturnTime

#print axioms ReturnTime.mode_balance
#print axioms ReturnTime.nonpos_current
#print axioms ReturnTime.dark_endpoint
#print axioms ReturnTime.propagate_zero
#print axioms ReturnTime.mode_stable
