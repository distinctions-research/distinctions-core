module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# How many stock energies can hide a change of moments?

The finite algebraic core. Weights may be signed. The physics enters through
the update for raw stock moments. If each handover leaves the stock and the
delivered job independent in energy, divide the two job moment-generating
series. If the quotient minus one starts in degree m, the raw update at
degree r has terms j ≤ r−m and a nonzero coefficient at j=r−m.
Those coefficients must be the same across the handovers.

We prove a lower bound of n*m+1 distinct stock energies after n handovers.
No assertion about analytic convergence or quantum dynamics is needed here.
-/

noncomputable section
namespace MomentStock

/-- Raw moment, also defined for signed weights. -/
def moment (s : Finset ℝ) (w : ℝ → ℝ) (r : ℕ) : ℝ :=
  ∑ x ∈ s, w x * x ^ r

/-- A signed law on d different energies is fixed by its first d moments. -/
theorem vanishing (s : Finset ℝ) (w : ℝ → ℝ)
    (h : ∀ r < s.card, moment s w r = 0) : ∀ x ∈ s, w x = 0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert a s ha ih =>
    have hm (r : ℕ) (hr : r < s.card + 1) :
        w a * a ^ r + moment s w r = 0 := by
      have e := h r (by rwa [Finset.card_insert_of_notMem ha])
      simpa only [moment, Finset.sum_insert ha] using e
    have hh (r : ℕ) (hr : r < s.card) :
        moment s (fun x => w x * (x - a)) r = 0 := by
      have hstep : moment s (fun x => w x * (x - a)) r =
          moment s w (r+1) - a * moment s w r := by
        unfold moment
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro x _
        ring
      rw [hstep]
      have e := hm (r+1) (by omega)
      rw [pow_succ] at e
      linarith only [e, congrArg (a * ·) (hm r (by omega))]
    have hz (x : ℝ) (hx : x ∈ s) : w x = 0 := by
      have e := ih _ hh x hx
      have hxa : x ≠ a := by intro hxa; exact ha (hxa ▸ hx)
      exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hxa)
    intro x hx
    rcases Finset.mem_insert.mp hx with hxa|hx
    · subst x
      have hs : moment s w 0 = 0 := by
        exact Finset.sum_eq_zero fun y hy => by rw [hz y hy, zero_mul]
      simpa only [pow_zero, mul_one, hs, add_zero] using hm 0 (by omega)
    · exact hz x hx

/-- The first nonzero raw moment is number q, starting at zero. -/
def first (s : Finset ℝ) (w : ℝ → ℝ) (q : ℕ) : Prop :=
  (∀ r < q, moment s w r = 0) ∧ moment s w q ≠ 0

theorem support (s : Finset ℝ) (w : ℝ → ℝ) (q : ℕ)
    (h : first s w q) : q+1 ≤ s.card := by
  by_contra hle
  have hz := vanishing s w (fun r hr => h.1 r (by omega))
  exact h.2 (Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_mul])

def difference (w : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  w (j+1) x - w j x

theorem moment_difference (s : Finset ℝ) (w : ℕ → ℝ → ℝ) (j r : ℕ) :
    moment s (difference w j) r = moment s (w (j+1)) r - moment s (w j) r := by
  simp only [moment, difference, sub_mul, Finset.sum_sub_distrib]

/-- Equivalent to the raw-moment recursion induced by a fixed quotient.
    The range is empty when r < m. -/
def update (s : Finset ℝ) (w : ℕ → ℝ → ℝ) (m n : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ j < n, ∀ r, moment s (difference w j) r =
    ∑ l ∈ Finset.range (r+1-m), a r l * moment s (w j) l

theorem update_difference {s : Finset ℝ} {w : ℕ → ℝ → ℝ} {m n : ℕ}
    {a : ℕ → ℕ → ℝ} (h : update s w m (n+1) a) :
    update s (difference w) m n a := by
  intro j hj r
  rw [moment_difference, h (j+1) (by omega), h j (by omega), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [moment_difference, mul_sub]

theorem advance {s : Finset ℝ} {w : ℕ → ℝ → ℝ} {m n q : ℕ}
    {a : ℕ → ℕ → ℝ} (h : update s w m (n+1) a)
    (ha : ∀ r, a (r+m) r ≠ 0) (h0 : first s (w 0) q) :
    first s (difference w 0) (q+m) := by
  constructor
  · intro r hr
    rw [h 0 (by omega)]
    apply Finset.sum_eq_zero
    intro l hl
    rw [Finset.mem_range] at hl
    rw [h0.1 l (by omega), mul_zero]
  · rw [h 0 (by omega), show q+m+1-m = q+1 by omega, Finset.sum_range_succ]
    have e : ∑ l ∈ Finset.range q, a (q+m) l * moment s (w 0) l = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      rw [h0.1 l (Finset.mem_range.mp hl), mul_zero]
    rw [e, zero_add]
    exact mul_ne_zero (ha q) h0.2

theorem finite_difference {s : Finset ℝ} {w : ℕ → ℝ → ℝ} {m n q : ℕ}
    {a : ℕ → ℕ → ℝ} (h : update s w m n a)
    (ha : ∀ r, a (r+m) r ≠ 0) (h0 : first s (w 0) q) :
    ∃ f : ℝ → ℝ, first s f (q+n*m) := by
  induction n generalizing w q with
  | zero => simpa using (show ∃ f : ℝ → ℝ, first s f q from ⟨_, h0⟩)
  | succ n ih =>
    rw [Nat.succ_mul, show q + (n*m+m) = q+m+n*m by omega]
    exact ih (update_difference h) (advance h ha h0)

/-- n independent handovers changing the moment of order m first require
    at least n*m+1 distinct energies in the stock, including intermediate dates. -/
theorem stock_bound {s : Finset ℝ} {w : ℕ → ℝ → ℝ} {m n : ℕ}
    {a : ℕ → ℕ → ℝ} (h : update s w m n a)
    (ha : ∀ r, a (r+m) r ≠ 0) (h0 : moment s (w 0) 0 = 1) :
    n*m + 1 ≤ s.card := by
  have init : first s (w 0) 0 := ⟨by intros; omega, by rw [h0]; exact one_ne_zero⟩
  obtain ⟨f,hf⟩ := finite_difference h ha init
  simpa using support s f _ hf

end MomentStock

#print axioms MomentStock.vanishing
#print axioms MomentStock.support
#print axioms MomentStock.moment_difference
#print axioms MomentStock.update_difference
#print axioms MomentStock.advance
#print axioms MomentStock.finite_difference
#print axioms MomentStock.stock_bound
