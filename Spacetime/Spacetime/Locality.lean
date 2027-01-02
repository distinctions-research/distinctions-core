module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.Ring

/-!
# The degree price of exact phase alignment

ReturnHome X, “The price of certainty”, gives a parity proof of the
Johnson scheme threshold of Vinet and Zhan (Theorem 3.7). We prove the
real polynomial interpolation statement for every positive r, after
measuring phases in units of π. For the exact test, the zeroth phase
is fixed modulo two. For the approximate test the constant term is
free. At a power-of-two endpoint m we compute the exact minimum
possible worst-node phase error below degree m as 1 / binom(2m,m).
This is a phase statement. Transfer probability uses spectral weights.

The physical translation requires a separate identification of the
restricted evolution with a polynomial on the Johnson spectrum and
a correspondence between degree d and support on at most 2d sites.
-/

@[expose] public section
noncomputable section

namespace ExchangeLocality

open Polynomial Finset

/-- Shifted Johnson eigenvalues. -/
def node (l : ℕ) : ℝ := ↑(l * (l + 1))

theorem node_injective : Function.Injective node := by
  have h : StrictMono node := by
    intro a b hab
    exact Nat.cast_lt.mpr (Nat.mul_lt_mul_of_lt_of_lt hab (Nat.succ_lt_succ hab))
  exact h.injective

/-- The m-th Newton polynomial divided by (2m)!. -/
def basis : ℕ → ℝ[X]
  | 0 => 1
  | m + 1 => C ((↑((2*m+2)*(2*m+1) : ℕ) : ℝ)⁻¹) * (basis m * (X - C (node m)))

theorem degree_basis (m : ℕ) : (basis m).natDegree ≤ m := by
  induction m with
  | zero => simp [basis]
  | succ m ih =>
    rw [basis]
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [natDegree_X_sub_C]
    omega

private theorem next_choose (n k : ℕ) :
    (n+1).choose (k+2) * ((k+2)*(k+1)) = (n+1) * (n.choose k * (n-k)) := by
  rw [← mul_assoc, ← Nat.add_one_mul_choose_eq n (k+1), mul_assoc,
    Nat.choose_succ_right_eq]

/-- The change of basis on the nodes is integral and unit triangular. -/
theorem eval_basis (l m : ℕ) :
    (basis m).eval (node l) = ((l+m).choose (2*m) : ℝ) := by
  induction m with
  | zero => simp [basis]
  | succ m ih =>
    rw [basis, eval_mul, eval_C, eval_mul, eval_sub, eval_X, eval_C, ih]
    have hd : (↑((2*m+2)*(2*m+1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    apply mul_left_cancel₀ hd
    rw [mul_inv_cancel_left₀ hd, show 2 * (m+1) = 2*m+2 by omega,
      show l + (m+1) = l+m+1 by omega, mul_comm (↑((2*m+2)*(2*m+1) : ℕ) : ℝ),
      ← Nat.cast_mul, next_choose]
    by_cases hl : m ≤ l
    · have h : l + m - 2 * m = l - m := by omega
      rw [h]
      simp only [node, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hl]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show l+m < 2*m by omega)]

theorem eval_before {l m : ℕ} (h : l < m) : (basis m).eval (node l) = 0 := by
  rw [eval_basis, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem eval_diagonal (m : ℕ) : (basis m).eval (node m) = 1 := by
  rw [eval_basis, two_mul, Nat.choose_self, Nat.cast_one]

/-- Lucas at a single binary digit. -/
theorem choose_digit (n a : ℕ) :
    (n.choose (2^a) : ZMod 2) = ↑(n / 2^a) := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_comm (2^a) 2]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := 2) (n := n) (k := 2 * 2^a)
    rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.choose_zero_right, one_mul] at h
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h, ih,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 2]

/-- A power-of-two column gives the difference of adjacent binary digits. -/
theorem column_parity (l a : ℕ) :
    ((l + 2^a).choose (2 * 2^a) : ZMod 2) =
      ↑(l / 2^a) - ↑(l / 2^(a+1)) := by
  rw [← pow_succ', choose_digit, pow_succ, ← Nat.div_div_eq_div_mul,
    Nat.add_div_right _ (Nat.pow_pos (by decide : 0 < 2)),
    ← Nat.div_div_eq_div_mul, eq_sub_iff_add_eq, ← Nat.cast_add,
    ZMod.natCast_eq_natCast_iff']
  omega

/-- A real value has parity b when it is an integer whose residue is b. -/
def HasParity (x : ℝ) (b : ZMod 2) := ∃ n : ℤ, x = n ∧ (n : ZMod 2) = b

theorem HasParity.unique {x : ℝ} {a b : ZMod 2}
    (h : HasParity x a) (g : HasParity x b) : a = b := by
  obtain ⟨n, hn, rfl⟩ := h
  obtain ⟨m, hm, rfl⟩ := g
  rw [Int.cast_inj.mp (hn.symm.trans hm)]

theorem HasParity.sub {x y : ℝ} {a b : ZMod 2}
    (h : HasParity x a) (g : HasParity y b) : HasParity (x-y) (a-b) := by
  obtain ⟨n, rfl, rfl⟩ := h
  obtain ⟨m, rfl, rfl⟩ := g
  exact ⟨n-m, (Int.cast_sub ..).symm, Int.cast_sub ..⟩

theorem HasParity.add {x y : ℝ} {a b : ZMod 2}
    (h : HasParity x a) (g : HasParity y b) : HasParity (x+y) (a+b) := by
  obtain ⟨n, rfl, rfl⟩ := h
  obtain ⟨m, rfl, rfl⟩ := g
  exact ⟨n+m, (Int.cast_add ..).symm, Int.cast_add ..⟩

/-- Use every power-of-two column whose exponent is strictly below d. -/
def staircase (d : ℕ) : ℝ[X] := ∑ i ∈ range d, basis (2^i)

theorem degree_staircase (d : ℕ) : (staircase d).natDegree < 2^d := by
  have hp : 0 < 2^d := Nat.pow_pos (by decide)
  suffices (staircase d).natDegree ≤ 2^d - 1 by omega
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' := Nat.pow_lt_pow_right (by decide : 1 < 2) (mem_range.mp hi)
  exact (degree_basis (2^i)).trans (by omega)

/-- Telescoping the adjacent digit differences leaves a single high-bit error. -/
theorem parity_staircase (l d : ℕ) :
    HasParity ((staircase d).eval (node l)) ((l : ZMod 2) - ↑(l / 2^d)) := by
  induction d with
  | zero =>
    exact ⟨0, by simp [staircase], by simp⟩
  | succ d ih =>
    have hc : HasParity ((basis (2^d)).eval (node l))
        (↑(l / 2^d) - ↑(l / 2^(d+1))) := by
      refine ⟨↑((l + 2^d).choose (2 * 2^d)), ?_, ?_⟩
      · rw [eval_basis, Int.cast_natCast]
      · rw [Int.cast_natCast, column_parity]
    rw [show staircase (d+1) = staircase d + basis (2^d) by
      unfold staircase; rw [sum_range_succ], eval_add]
    simpa only [sub_add_sub_cancel] using ih.add hc

/-- The exact phase congruences, normalized by the phase on the zeroth node. -/
def Aligns (p : ℝ[X]) (r : ℕ) : Prop :=
  ∀ l ≤ r, HasParity (p.eval (node l)) (l : ZMod 2)

theorem align_staircase {d r : ℕ} (hr : r < 2^d) : Aligns (staircase d) r := by
  intro l hl
  simpa only [Nat.div_eq_of_lt (hl.trans_lt hr), Nat.cast_zero, sub_zero]
    using parity_staircase l d

private theorem even_extension {p : ℝ[X]} {m : ℕ} (hm : 0 < m)
    (hp : p.natDegree < m) (h : ∀ l < m, HasParity (p.eval (node l)) 0) :
    ∀ l, HasParity (p.eval (node l)) 0 := by
  have approx : ∀ s ≤ m, ∃ q : ℝ[X], q.natDegree < m ∧
      (∀ l, HasParity (q.eval (node l)) 0) ∧ (∀ l < s, q.eval (node l) = p.eval (node l)) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨0, by simpa using hm, ?_, by simp⟩
      intro l
      exact ⟨0, by simp, by simp⟩
    | succ s ih =>
      obtain ⟨q, hq, he, hmatch⟩ := ih (by omega)
      let u := p.eval (node s) - q.eval (node s)
      have hu : HasParity u 0 := by
        simpa only [sub_zero] using (h s hs).sub (he s)
      refine ⟨q + C u * basis s, ?_, ?_, ?_⟩
      · exact (natDegree_add_le _ _).trans_lt (max_lt hq
          (((natDegree_C_mul_le ..).trans (degree_basis s)).trans_lt hs))
      · intro l
        rw [eval_add, eval_mul, eval_C, eval_basis]
        have hm' : HasParity (u * ((l+s).choose (2*s) : ℝ)) 0 := by
          obtain ⟨n, hn, hn'⟩ := hu
          exact ⟨n * ((l+s).choose (2*s) : ℕ), by simp [hn], by simp [hn']⟩
        simpa only [add_zero] using (he l).add hm'
      · intro l hl
        rw [eval_add, eval_mul, eval_C]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | rfl
        · rw [eval_before hlt, mul_zero, add_zero, hmatch _ hlt]
        · rw [eval_diagonal, mul_one]
          unfold u
          ring
  obtain ⟨q, hq, he, hmatch⟩ := approx m (le_refl _)
  have eq : q = p := eq_of_natDegree_lt_card_of_eval_eq q p
    (f := fun i : Fin m => node i.val) (node_injective.comp Fin.val_injective)
    (fun i => hmatch _ i.isLt) (by rw [Fintype.card_fin]; exact max_lt hq hp)
  rwa [← eq]

/-- At every power of two up to r, a polynomial of smaller degree must
miss at least one required phase, even with arbitrary real coefficients. -/
theorem degree_floor {d r : ℕ} {p : ℝ[X]} (hr : 2^d ≤ r) (h : Aligns p r) :
    2^d ≤ p.natDegree := by
  by_contra! hp
  have hm : 0 < 2^d := Nat.pow_pos (by decide)
  have he : ∀ l, HasParity ((p - staircase d).eval (node l)) 0 := by
    refine even_extension hm ((natDegree_sub_le ..).trans_lt (max_lt hp (degree_staircase d))) ?_
    intro l hl
    rw [eval_sub]
    simpa only [sub_self] using
      (h l (hl.le.trans hr)).sub (align_staircase hl l le_rfl)
  have top := he (2^d)
  rw [eval_sub] at top
  have bad := top.unique ((h _ hr).sub (parity_staircase _ d))
  rw [Nat.div_self hm, Nat.cast_one, sub_sub_cancel] at bad
  exact zero_ne_one bad

/-- Exact threshold in the polynomial model, with k counting sites. -/
theorem locality_iff {r : ℕ} (hr : 0 < r) (k : ℕ) :
    (∃ p : ℝ[X], p.natDegree ≤ k / 2 ∧ Aligns p r) ↔ 2 * 2 ^ (Nat.log 2 r) ≤ k := by
  constructor
  · rintro ⟨p, hp, ha⟩
    have hx := degree_floor (Nat.pow_log_le_self 2 hr.ne') ha
    omega
  · intro hk
    refine ⟨staircase (Nat.log 2 r + 1), ?_, align_staircase (Nat.lt_pow_succ_log_self
      (by decide : 1 < 2) r)⟩
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hi' := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_of_lt_succ (mem_range.mp hi))
    exact (degree_basis (2^i)).trans (hi'.trans (by omega))

/-!
## A quantitative obstruction at fixed size

Even allowing arbitrary real coefficients, a polynomial of degree
less than m = 2^d cannot approach the phase congruences arbitrarily
closely. The bound below uses the extrapolation norm from the first m
nodes to the next node. It need not give a useful large-size estimate.
-/

/-- Reciprocal of the ℓ¹ norm of the relation among m+1 evaluations. -/
def phaseGap (m : ℕ) : ℝ :=
  1 / (1 + ∑ i ∈ range m, |(Lagrange.basis (range m) node i).eval (node m)|)

theorem phaseGap_pos (m : ℕ) : 0 < phaseGap m :=
  div_pos one_pos (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _))

private theorem interpolant_degree {m : ℕ} (hm : 0 < m) (z : ℕ → ℝ) :
    (Lagrange.interpolate (range m) node z).natDegree < m := by
  by_cases h0 : Lagrange.interpolate (range m) node z = 0
  · rw [h0, natDegree_zero]
    exact hm
  apply (natDegree_lt_iff_degree_lt h0).mpr
  have hi := Lagrange.degree_interpolate_lt (s := range m) z node_injective.injOn
  rwa [card_range] at hi

private theorem extrapolate {m : ℕ} {p : ℝ[X]} {ε : ℝ}
    (hp : p.natDegree < m) (h : ∀ i < m, |p.eval (node i)| ≤ ε) :
    |p.eval (node m)| ≤ ε * ∑ i ∈ range m, |(Lagrange.basis (range m) node i).eval (node m)| := by
  have hp' : p.degree < ↑(range m).card := by
    rw [card_range, Nat.cast_withBot]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp)
  conv_lhs =>
    rw [Lagrange.eq_interpolate node_injective.injOn hp', Lagrange.interpolate_apply,
      eval_finsetSum]
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [eval_mul, eval_C, abs_mul]
  exact mul_le_mul_of_nonneg_right (h i (mem_range.mp hi)) (abs_nonneg _)

private theorem next_node_gap {d : ℕ} {q : ℝ[X]} {z : ℝ}
    (hq : q.natDegree < 2^d)
    (h : ∀ l < 2^d, HasParity (q.eval (node l)) (l : ZMod 2))
    (hz : HasParity z ((2^d : ℕ) : ZMod 2)) :
    1 ≤ |q.eval (node (2^d)) - z| := by
  have he : ∀ l, HasParity ((q - staircase d).eval (node l)) 0 := by
    refine even_extension (Nat.pow_pos (by decide))
      ((natDegree_sub_le ..).trans_lt (max_lt hq (degree_staircase d))) ?_
    intro l hl
    rw [eval_sub]
    simpa only [sub_self] using (h l hl).sub (align_staircase hl l le_rfl)
  have top := he (2^d)
  rw [eval_sub] at top
  have hq' := (top.add (parity_staircase (2^d) d)).sub hz
  rw [sub_add_cancel, zero_add, Nat.div_self (Nat.pow_pos (by decide)), Nat.cast_one,
    sub_right_comm, sub_self, zero_sub] at hq'
  obtain ⟨n, hn, hn'⟩ := hq'
  have hn0 : n ≠ 0 := by
    intro hz'
    simp [hz'] at hn'
  rw [hn, ← Int.cast_abs, ← Int.cast_one (R := ℝ), Int.cast_le]
  exact Int.one_le_abs hn0

/-- For an error ε on every node up to a power of two, a degree below
that power forces ε to exceed or equal an explicit positive bound.
The targets z may include independently chosen even shifts at each node. -/
theorem uniform_gap {d : ℕ} {p : ℝ[X]} {ε : ℝ} {z : ℕ → ℝ}
    (hp : p.natDegree < 2^d)
    (hz : ∀ l ≤ 2^d, HasParity (z l) (l : ZMod 2))
    (he : ∀ l ≤ 2^d, |p.eval (node l) - z l| ≤ ε) :
    phaseGap (2^d) ≤ ε := by
  let m := 2^d
  let q := Lagrange.interpolate (range m) node z
  have hq : q.natDegree < m := interpolant_degree (Nat.pow_pos (by decide)) z
  have hmatch : ∀ i < m, q.eval (node i) = z i := fun i hi =>
    Lagrange.eval_interpolate_at_node z node_injective.injOn (mem_range.mpr hi)
  have ht : 1 ≤ |q.eval (node m) - z m| := by
    refine next_node_gap (d := d) hq ?_ (hz _ le_rfl)
    intro i hi
    rw [hmatch i hi]
    exact hz i hi.le
  have hb := extrapolate (m := m) (ε := ε) (p := p - q)
    ((natDegree_sub_le ..).trans_lt (max_lt hp hq)) (by
      intro i hi
      rw [eval_sub, hmatch i hi]
      exact he i hi.le)
  rw [eval_sub, abs_sub_comm] at hb
  unfold phaseGap
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)),
    mul_add, mul_one, add_comm ε]
  exact ht.trans ((abs_sub_le _ (p.eval (node m)) _).trans (add_le_add hb (he _ le_rfl)))

/-- At a power-of-two endpoint this positive separation is optimal
among all polynomials of strictly smaller degree, even with independent
even shifts of each target. The criterion here is worst-node absolute
phase error in units of π, allowing the constant phase to vary. -/
theorem minimax_phase_iff (d : ℕ) (ε : ℝ) :
    (∃ (p : ℝ[X]) (z : ℕ → ℝ), p.natDegree < 2^d ∧
      (∀ l ≤ 2^d, HasParity (z l) (l : ZMod 2)) ∧
      (∀ l ≤ 2^d, |p.eval (node l) - z l| ≤ ε)) ↔ phaseGap (2^d) ≤ ε := by
  constructor
  · rintro ⟨p, z, hp, hz, he⟩
    exact uniform_gap hp hz he
  intro hε
  let m := 2^d
  let δ := phaseGap m
  have hδ : 0 ≤ δ := (phaseGap_pos m).le
  let w (i : ℕ) := (Lagrange.basis (range m) node i).eval (node m)
  let e (i : ℕ) := if 0 ≤ w i then δ else -δ
  let q := Lagrange.interpolate (range m) node e
  have hq : q.natDegree < m := interpolant_degree (Nat.pow_pos (by decide)) e
  have hs : q.eval (node m) = δ * ∑ i ∈ range m, |w i| := by
    unfold q
    rw [Lagrange.interpolate_apply, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C]
    change e i * w i = δ * |w i|
    unfold e
    split
    · rename_i h
      rw [abs_of_nonneg h]
    · rename_i h
      rw [abs_of_nonpos (le_of_not_ge h), mul_neg, neg_mul]
  have hlast : q.eval (node m) - 1 = -δ := by
    have hmul : δ * (1 + ∑ i ∈ range m, |w i|) = 1 :=
      div_mul_cancel₀ 1 (add_pos_of_pos_of_nonneg one_pos
        (sum_nonneg fun _ _ => abs_nonneg _)).ne'
    rw [mul_one_add] at hmul
    rw [hs, ← hmul]
    ring
  let z (l : ℕ) := (staircase d).eval (node l) + if l = m then 1 else 0
  refine ⟨staircase d + q, z,
    (natDegree_add_le ..).trans_lt (max_lt (degree_staircase d) hq), ?_, ?_⟩
  · intro l hl
    unfold z
    rcases Nat.lt_or_eq_of_le hl with hi | rfl
    · rw [ite_eq_right hi.ne, add_zero]
      exact align_staircase hi l le_rfl
    · rw [ite_eq_left rfl]
      have h := (parity_staircase (2^d) d).add
        (show HasParity 1 1 from ⟨1, by simp, by simp⟩)
      rw [Nat.div_self (Nat.pow_pos (by decide)), Nat.cast_one, sub_add_cancel] at h
      exact h
  · intro l hl
    unfold z
    rw [eval_add, add_sub_add_left_eq_sub]
    rcases Nat.lt_or_eq_of_le hl with hi | rfl
    · rw [ite_eq_right hi.ne, sub_zero]
      have hi' : q.eval (node l) = e l :=
        Lagrange.eval_interpolate_at_node e node_injective.injOn (mem_range.mpr hi)
      rw [hi']
      unfold e
      split <;> simpa only [abs_neg, abs_of_nonneg hδ] using (show δ ≤ ε from hε)
    · rw [ite_eq_left rfl, hlast, abs_neg, abs_of_nonneg hδ]
      exact hε

/-!
## Closed form of the gap

The magnitudes of the extrapolation weights are consecutive binomial
differences. Their sum telescopes, giving the reciprocal central
binomial coefficient for the optimum.
-/

private def spread (m i : ℕ) :=
  ∏ j ∈ (range (m+1)).erase i, |node i - node j|

private theorem node_distance {i j : ℕ} (h : j ≤ i) :
    |node i - node j| = (↑(i-j) : ℝ) * ↑(i+1+j) := by
  have he : node i - node j = (↑(i-j) : ℝ) * ↑(i+1+j) := by
    simp only [node, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h]
    ring
  rw [he, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]

private theorem spread_top (m : ℕ) : spread m m = ↑(2*m).factorial := by
  unfold spread
  rw [range_add_one, erase_insert notMem_range_self, two_mul, ← Nat.factorial_mul_ascFactorial,
    ← Nat.descFactorial_self m, Nat.ascFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
    Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, ← prod_mul_distrib]
  exact prod_congr rfl fun i hi => node_distance (mem_range.mp hi).le

private theorem spread_ne_zero (m i : ℕ) : spread m i ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j hj => abs_ne_zero.mpr (sub_ne_zero.mpr ?_)
  exact node_injective.ne (mem_erase.mp hj).1.symm

private theorem spread_eval {i m : ℕ} (hi : i ≤ m) :
    spread m i * ↑(2*i+1) = (↑(m-i).factorial : ℝ) * ↑(m+i+1).factorial := by
  induction m, hi using Nat.le_induction with
  | base =>
    rw [spread_top, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.factorial_succ,
      ← two_mul, Nat.cast_mul, mul_comm]
  | succ m him ih =>
    have hs : spread (m+1) i = |node (m+1) - node i| * spread m i := by
      unfold spread
      rw [range_add_one, erase_insert_of_ne (by omega : m+1 ≠ i), prod_insert (by simp),
        abs_sub_comm (node i) (node (m+1))]
    rw [hs, node_distance (by omega), mul_assoc, ih,
      show m+1-i = (m-i)+1 by omega, show m+1+i+1 = (m+i+1)+1 by omega,
      Nat.factorial_succ (m-i), Nat.factorial_succ (m+i+1),
      show m+1+1+i = m+i+1+1 by omega, Nat.cast_mul, Nat.cast_mul]
    ring

private theorem extrapolation_scale {i m : ℕ} (hi : i < m) :
    |(Lagrange.basis (range m) node i).eval (node m)| * spread m i = ↑(2*m).factorial := by
  have hs : spread m i = |node i - node m| * spread (m-1) i := by
    unfold spread
    rw [range_add_one, erase_insert_of_ne hi.ne', prod_insert (by simp),
      Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hm : spread (m-1) i = ∏ j ∈ (range m).erase i, |node i - node j| := by
    unfold spread
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub,
    eval_X, abs_prod, abs_mul, abs_inv, prod_mul_distrib, prod_inv_distrib]
  rw [hs, ← hm, ← mul_assoc, mul_comm (spread (m-1) i)⁻¹,
    mul_right_comm _ (spread (m-1) i)⁻¹, inv_mul_cancel_right₀ (spread_ne_zero _ _),
    abs_sub_comm (node i) (node m), prod_erase_mul _ _ (mem_range.mpr hi), ← spread_top]
  unfold spread
  rw [range_add_one, erase_insert notMem_range_self]

theorem weight_formula {i m : ℕ} (hi : i < m) :
    |(Lagrange.basis (range m) node i).eval (node m)| =
      ((2*m).choose (m+i) : ℝ) - ((2*m).choose (m+i+1) : ℝ) := by
  have hc : (((2*m).choose (m+i) : ℝ) - ((2*m).choose (m+i+1) : ℝ)) * ↑(m+i+1) =
      ((2*m).choose (m+i) : ℝ) * ↑(2*i+1) := by
    rw [sub_mul, ← Nat.cast_mul ((2*m).choose (m+i+1)), Nat.choose_succ_right_eq,
      show 2*m-(m+i) = m-i by omega, Nat.cast_mul, ← mul_sub,
      ← Nat.cast_sub (show m-i ≤ m+i+1 by omega), show m+i+1-(m-i) = 2*i+1 by omega]
  have hf : ((2*m).choose (m+i) : ℝ) * ↑(m+i).factorial * ↑(m-i).factorial =
      ↑(2*m).factorial := by
    have hn := Nat.choose_mul_factorial_mul_factorial (show m+i ≤ 2*m by omega)
    rw [show 2*m-(m+i) = m-i by omega] at hn
    rw [← Nat.cast_mul, ← Nat.cast_mul, hn]
  apply mul_right_cancel₀ (spread_ne_zero m i)
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (by omega : 2*i+1 ≠ 0) :
      (↑(2*i+1) : ℝ) ≠ 0)
  rw [extrapolation_scale hi, mul_assoc, spread_eval hi.le, Nat.factorial_succ (m+i),
    Nat.cast_mul]
  conv_lhs => rw [← hf]
  conv_rhs =>
    rw [mul_left_comm _ (↑(m-i).factorial : ℝ), ← mul_assoc _ (↑(m+i+1) : ℝ), hc]
  ring

/-- The optimal error at endpoint m = 2^d is π / binom(2m,m) in radians. -/
theorem phaseGap_eq (m : ℕ) : phaseGap m = 1 / ((2*m).choose m : ℝ) := by
  have hs : (∑ i ∈ range m, |(Lagrange.basis (range m) node i).eval (node m)|) =
      ((2*m).choose m : ℝ) - 1 := by
    calc
      _ = ∑ i ∈ range m, (((2*m).choose (m+i) : ℝ) - ((2*m).choose (m+(i+1)) : ℝ)) := by
        refine sum_congr rfl fun i hi => ?_
        rw [weight_formula (mem_range.mp hi), Nat.add_assoc]
      _ = _ := by
        rw [sum_range_sub' (fun i => ((2*m).choose (m+i) : ℝ)), Nat.add_zero, ← two_mul,
          Nat.choose_self, Nat.cast_one]
  rw [phaseGap, hs, add_sub_cancel]

/-- Exact minimax statement in units of π, with independently chosen
parity-compatible integer targets and a free constant phase. -/
theorem minimax_closed_form (d : ℕ) (ε : ℝ) :
    (∃ (p : ℝ[X]) (z : ℕ → ℝ), p.natDegree < 2^d ∧
      (∀ l ≤ 2^d, HasParity (z l) (l : ZMod 2)) ∧
      (∀ l ≤ 2^d, |p.eval (node l) - z l| ≤ ε)) ↔
        1 / ((2 * 2^d).choose (2^d) : ℝ) ≤ ε := by
  rw [minimax_phase_iff, phaseGap_eq]

/-- For arbitrary positive size, restricting to the largest power-of-two
prefix gives an explicit lower bound below the locality threshold. -/
theorem subthreshold_error {r k : ℕ} {p : ℝ[X]} {ε : ℝ} {z : ℕ → ℝ}
    (hr : 0 < r) (hk : k < 2 * 2 ^ Nat.log 2 r) (hp : p.natDegree ≤ k / 2)
    (hz : ∀ l ≤ r, HasParity (z l) (l : ZMod 2))
    (he : ∀ l ≤ r, |p.eval (node l) - z l| ≤ ε) :
    1 / ((2 * 2 ^ Nat.log 2 r).choose (2 ^ Nat.log 2 r) : ℝ) ≤ ε := by
  have hm := Nat.pow_log_le_self 2 hr.ne'
  exact (minimax_closed_form (Nat.log 2 r) ε).mp
    ⟨p, z, by omega, fun l hl => hz l (hl.trans hm), fun l hl => he l (hl.trans hm)⟩

end ExchangeLocality
