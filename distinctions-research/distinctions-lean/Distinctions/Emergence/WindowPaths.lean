module

public import Distinctions.Emergence.HalfWindow
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Two half-windows with hidden transitions

`Return_and_record.md` §§3–4. The source and receiver have binary
displacements. Other accepted clock epochs move a hidden state in a
finite type H (including virtual self transitions). Missing rate is
rejection of the experiment, for example a forbidden coordinate change.
The final acceptance probability can depend on the hidden state and
the receiver displacement. The two source changes restore the source.

The transfer recursion uses rates before division by the common clock
rate. This division cancels against the powers in the Poisson masses.
-/

namespace Distinctions.Emergence.Window
noncomputable section

structure Model (H : Type*) [Fintype H] where
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  clock : ℝ
  other : Bool → Bool → H → H → ℝ
  post : Bool → H → ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  u_pos : 0 < u
  v_pos : 0 < v
  clock_pos : 0 < clock
  other_nonneg : ∀ s r x y, 0 ≤ other s r x y
  budget : ∀ (s r : Bool) x,
    (if s then v else u) + (if r then b else a) + ∑ y, other s r x y ≤ clock
  post_mem : ∀ r x, 0 < post r x ∧ post r x ≤ 1

variable {H : Type*} [Fintype H] (M : Model H)

/-- Sum of path rate products for n epochs with exactly k source flips.
The current displacements are s and r. The continuation f receives the
final receiver displacement and the final hidden state. -/
def segment : ℕ → ℕ → Bool → Bool → H → (Bool → H → ℝ) → ℝ
  | 0, k, _, r, x, f => if k = 0 then f r x else 0
  | n+1, k, s, r, x, f =>
      (if s then M.v else M.u) * segment n k s (!r) x f +
      (if k = 0 then 0 else (if r then M.b else M.a) * segment n (k-1) (!s) r x f) +
      ∑ y, M.other s r x y * segment n k s r y f

theorem segment_bounds (n k : ℕ) (s r : Bool) (x : H) (f : Bool → H → ℝ)
    {d : ℝ} (hd : 0 ≤ d) (hf : ∀ r x, 0 ≤ f r x ∧ f r x ≤ d) :
    0 ≤ segment M n k s r x f ∧ segment M n k s r x f ≤ M.clock^n * d := by
  have hc := M.clock_pos
  induction n generalizing k s r x with
  | zero =>
    simp only [segment, pow_zero, one_mul]
    split
    · exact hf _ _
    · exact ⟨le_rfl, hd⟩
  | succ n ih =>
    let b := M.clock^n * d
    have hb : 0 ≤ b := mul_nonneg (pow_nonneg hc.le _) hd
    have hr : 0 ≤ (if s then M.v else M.u) := by
      split
      · exact M.v_pos.le
      · exact M.u_pos.le
    have hs : 0 ≤ (if r then M.b else M.a) := by
      split
      · exact M.b_pos.le
      · exact M.a_pos.le
    rw [segment]
    constructor
    · refine add_nonneg (add_nonneg (mul_nonneg hr (ih _ _ _ _).1) ?_)
        (Finset.sum_nonneg fun y _ =>
          mul_nonneg (M.other_nonneg _ _ _ _) (ih _ _ _ _).1)
      split
      · exact le_rfl
      · exact mul_nonneg hs (ih _ _ _ _).1
    · refine le_trans ?_ ((mul_le_mul_of_nonneg_right (M.budget s r x) hb).trans_eq
        (show M.clock * b = M.clock^(n+1) * d by rw [pow_succ', mul_assoc]))
      rw [add_mul, add_mul, Finset.sum_mul]
      refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih _ _ _ _).2 hr) ?_)
        (Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (ih _ _ _ _).2 (M.other_nonneg _ _ _ _))
      split
      · exact mul_nonneg hs hb
      · exact mul_le_mul_of_nonneg_left (ih _ _ _ _).2 hs

/-- i is the number of late source changes. The initial source displacement
in the late half is odd exactly for the split row. -/
def both (i : Fin 3) (e : Bool) (x : H) (l m : ℕ) : ℝ :=
  segment M l (2-i.val) false false x fun r y =>
    segment M m i.val (decide (i.val = 1)) r y fun r' z =>
      if r' = e then M.post e z else 0

theorem both_bounds (i : Fin 3) (e : Bool) (x : H) (l m : ℕ) :
    0 ≤ both M i e x l m ∧ both M i e x l m ≤ M.clock^(l+m) := by
  rw [pow_add]
  refine segment_bounds M _ _ _ _ _ _ (pow_nonneg M.clock_pos.le _) ?_
  intro r y
  rw [← mul_one (M.clock^m)]
  refine segment_bounds M _ _ _ _ _ _ zero_le_one ?_
  intro r' z
  split
  · exact ⟨(M.post_mem _ _).1.le, (M.post_mem _ _).2⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Coefficient after grouping two half-window Poisson series by the
total number of epochs. Their common exponential factor is omitted. -/
def coeff (i : Fin 3) (e : Bool) (x : H) (n : ℕ) : ℝ :=
  (∑ l ∈ Finset.range (n+1), both M i e x l (n-l) /
    (l.factorial * ((n-l).factorial : ℝ))) / 2^n

theorem coeff_bounds (i : Fin 3) (e : Bool) (x : H) (n : ℕ) :
    0 ≤ coeff M i e x n ∧ coeff M i e x n ≤ M.clock^n := by
  have hc := M.clock_pos
  unfold coeff
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun l _ =>
      div_nonneg (both_bounds M i e x l (n-l)).1 (by positivity)) (by positivity)
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^n)).mpr
    calc
      _ ≤ ∑ _l ∈ Finset.range (n+1), M.clock^n := by
        refine Finset.sum_le_sum fun l hl => ?_
        have h := both_bounds M i e x l (n-l)
        rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hl))] at h
        refine (div_le_self h.1 ?_).trans h.2
        exact one_le_mul_of_one_le_of_one_le
          (by exact_mod_cast Nat.factorial_pos l) (by exact_mod_cast Nat.factorial_pos (n-l))
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (by exact_mod_cast (Nat.lt_two_pow_self (n := n))) (pow_nonneg hc.le _)

/-- Ordered areas of the two source times, in units of the full window. -/
def area : Fin 3 → ℝ := ![1/8, 1/4, 1/8]

theorem area_pos (i : Fin 3) : 0 < area i := by
  fin_cases i <;> norm_num [area]

theorem below_two (i : Fin 3) (e : Bool) (x : H) (n : ℕ) (hn : n < 2) :
    coeff M i e x n = 0 := by
  interval_cases n <;> fin_cases i <;>
    simp [coeff, both, segment, Finset.sum_range_succ]

theorem two (i : Fin 3) (x : H) :
    coeff M i false x 2 = M.post false x * M.a^2 * area i := by
  fin_cases i <;>
    norm_num [coeff, both, segment, area, Finset.sum_range_succ, Nat.factorial] <;> ring

theorem below_three (i : Fin 3) (x : H) (n : ℕ) (hn : n < 3) :
    coeff M i true x n = 0 := by
  by_cases h : n < 2
  · exact below_two _ _ _ _ _ h
  have hn' : n = 2 := by omega
  subst n
  fin_cases i <;> simp [coeff, both, segment, Finset.sum_range_succ]

open Matrix

theorem three (i : Fin 3) (x : H) :
    coeff M i true x 3 = M.post true x * area i *
      (halfWindow *ᵥ ![M.a^2 * M.u, M.a * M.v * M.b, M.u * M.b^2]) i := by
  fin_cases i <;>
    norm_num [coeff, both, segment, area, Finset.sum_range_succ, Nat.factorial,
      halfWindow, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

end
end Distinctions.Emergence.Window
