module

public import Distinctions.Observer.Pairing
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Spectral entropy of a mixture of hidden pairings

In the product bases all amplitudes are real. We form the density matrix
as a weighted Gram product. Its nonzero eigenvalues control both the
dimension needed for the span and the purity of a separated subfamily.
Logarithms are natural. Zero eigenvalues contribute zero.
-/

namespace Distinctions.Observer.Pairing

open Equiv Finset Module Matrix
open scoped Matrix ComplexOrder

noncomputable section

variable {A : Type} [Fintype A]

private theorem positive_entry (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) :
    ∃ i, 0 < p i := by
  by_contra hn
  have hz (i) : p i = 0 := le_antisymm (le_of_not_gt (fun hi => hn ⟨i, hi⟩)) (hp i)
  simp [hz] at h

private theorem entropy_support (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) :
    (∑ i, -(p i * Real.log (p i))) ≤ Real.log (Fintype.card {i // p i ≠ 0} : ℝ) := by
  obtain ⟨i, hi⟩ := positive_entry p hp h
  let n := (Fintype.card {j // p j ≠ 0} : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨i, hi.ne'⟩⟩)
  have he (j) : -(p j * Real.log (p j)) ≤
      (if p j ≠ 0 then 1 else 0) / n - p j + p j * Real.log n := by
    by_cases hj : p j = 0
    · simp [hj]
    have hj' := lt_of_le_of_ne (hp j) (Ne.symm hj)
    have g := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < (1 / n) / p j by positivity)) (hp j)
    rw [Real.log_div (by positivity) hj, Real.log_div one_ne_zero hn.ne', Real.log_one,
      mul_sub (p j) (_ / _), mul_div_cancel₀ _ hj] at g
    rw [if_pos hj]
    linarith
  refine (sum_le_sum (s := univ) (fun j _ => he j)).trans_eq ?_
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, sum_boole, h,
    ← Fintype.card_subtype]
  change n / n - 1 + 1 * Real.log n = Real.log n
  rw [div_self hn.ne', sub_self, zero_add, one_mul]

private theorem entropy_square (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) :
    Real.exp (-(∑ i, -(p i * Real.log (p i)))) ≤ ∑ i, p i ^ 2 := by
  obtain ⟨i, hi⟩ := positive_entry p hp h
  let q := ∑ i, p i ^ 2
  have hq : 0 < q := sum_pos' (fun i _ => sq_nonneg _)
    ⟨i, mem_univ i, pow_pos hi 2⟩
  have he (j) : p j * Real.log (p j) ≤ p j ^ 2 / q - p j + p j * Real.log q := by
    by_cases hj : p j = 0
    · simp [hj]
    have hj' := lt_of_le_of_ne (hp j) (Ne.symm hj)
    have g := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hj' hq)) (hp j)
    rw [Real.log_div hj hq.ne', mul_sub (p j) (_ / _), ← mul_div_assoc, ← sq] at g
    linarith
  rw [sum_neg_distrib, neg_neg, ← Real.le_log_iff_exp_le hq]
  refine (sum_le_sum (s := univ) (fun j _ => he j)).trans_eq ?_
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, h]
  change q / q - 1 + 1 * Real.log q = Real.log q
  rw [div_self hq.ne', sub_self, zero_add, one_mul]

variable [DecidableEq A] {M : Matrix A A ℝ}

private theorem trace_eigs (h : M.IsHermitian) : M.trace = ∑ i, h.eigenvalues i := by
  conv_lhs => rw [h.spectral_theorem, trace_mul_cycle, unitary.coe_star_mul_self, one_mul,
    trace_diagonal]
  simp [RCLike.ofReal_real_eq_id]

private theorem trace_sq_eigs (h : M.IsHermitian) :
    (M * M).trace = ∑ i, h.eigenvalues i ^ 2 := by
  conv_lhs =>
    rw [h.spectral_theorem, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (star _),
      unitary.coe_star_mul_self, Matrix.mul_one, Matrix.mul_assoc _ (diagonal _) (diagonal _),
      diagonal_mul_diagonal, trace_mul_cycle, unitary.coe_star_mul_self, one_mul, trace_diagonal]
  simp [RCLike.ofReal_real_eq_id, sq]

variable {I : Type} [Fintype I] [DecidableEq I]
variable (D : Type) [Fintype D] [DecidableEq D]

/-- Each column is a Bell vector scaled by the square root of its weight. -/
def columns (s : Finset (Perm I)) (w : Perm I → ℝ) :
    Matrix (Registers I D) s ℝ :=
  Matrix.of fun u π => Real.sqrt (w π) * bell π u.1 u.2

def mixture (s : Finset (Perm I)) (w : Perm I → ℝ) :
    Matrix (Registers I D) (Registers I D) ℝ := columns D s w * (columns D s w)ᴴ

theorem mixture_pos (s : Finset (Perm I)) (w : Perm I → ℝ) :
    (mixture D s w).PosSemidef := posSemidef_self_mul_conjTranspose _

/-- Von Neumann entropy, used with nonnegative weights summing to one. -/
def entropy (s : Finset (Perm I)) (w : Perm I → ℝ) : ℝ :=
  let p := (mixture_pos D s w).1.eigenvalues
  ∑ i, -(p i * Real.log (p i))

omit [DecidableEq I] in
theorem mixture_apply {s : Finset (Perm I)} {w : Perm I → ℝ}
    (hw : ∀ π ∈ s, 0 ≤ w π) (u v : Registers I D) :
    mixture D s w u v =
      ∑ π ∈ s, w π * (bell π u.1 u.2 * bell π v.1 v.2) := by
  rw [mixture, Matrix.mul_apply, sum_subtype s (fun π => Iff.rfl)]
  refine sum_congr rfl (fun π _ => ?_)
  rw [conjTranspose_apply, star_trivial]
  simp only [columns, Matrix.of_apply]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw π π.property)]

variable [Nonempty D]

theorem mixture_trace {s : Finset (Perm I)} {w : Perm I → ℝ}
    (hw : ∀ π ∈ s, 0 ≤ w π) (hs : ∑ π ∈ s, w π = 1) :
    (mixture D s w).trace = 1 := by
  change ∑ u, mixture D s w u u = 1
  simp_rw [mixture_apply D hw]
  rw [sum_comm]
  simp_rw [← mul_sum, ← overlap_registers, overlap_self, mul_one]
  exact hs

omit [Nonempty D] in
/-- Any space containing the Bell vectors contains the columns of the
mixture matrix after the two basis indices are grouped into one. -/
theorem mixture_rank (s : Finset (Perm I)) (w : Perm I → ℝ)
    (V : Submodule ℝ ((I → D) → (I → D) → ℝ)) (hv : ∀ π ∈ s, bell π ∈ V) :
    (mixture D s w).rank ≤ Module.finrank ℝ V := by
  let flatten : ((I → D) → (I → D) → ℝ) →ₗ[ℝ] (Registers I D → ℝ) :=
    { toFun := fun f u => f u.1 u.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  rw [Matrix.rank_eq_finrank_span_cols]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le flatten V)
  apply Submodule.span_le.mpr
  rintro _ ⟨π,rfl⟩
  exact ⟨_, V.smul_mem (Real.sqrt (w π)) (hv π π.property), rfl⟩

/-- The support of every mixture fits in the same subspace. This bounds
the entropy even if the classical label has a much larger entropy. -/
theorem entropy_le {s : Finset (Perm I)} {w : Perm I → ℝ}
    (hw : ∀ π ∈ s, 0 ≤ w π) (hs : ∑ π ∈ s, w π = 1)
    (V : Submodule ℝ ((I → D) → (I → D) → ℝ)) (hv : ∀ π ∈ s, bell π ∈ V) :
    entropy D s w ≤ Real.log (Module.finrank ℝ V) := by
  let h := mixture_pos D s w
  have h1 := (trace_eigs h.1).symm.trans (mixture_trace D hw hs)
  refine (entropy_support _ h.eigenvalues_nonneg h1).trans (Real.log_le_log ?_ ?_)
  · obtain ⟨i, hi⟩ := positive_entry _ h.eigenvalues_nonneg h1
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨i, hi.ne'⟩⟩)
  · rw [← h.1.rank_eq_card_non_zero_eigs, Nat.cast_le]
    exact mixture_rank D s w V hv

omit [Nonempty D] [DecidableEq I] in
theorem mixture_uniform (s : Finset (Perm I)) (u v : Registers I D) :
    mixture D s (fun _ => 1 / (s.card : ℝ)) u v = density D s u v := by
  rw [mixture_apply D (fun _ _ => by positivity), ← mul_sum, density, one_div, div_eq_inv_mul]

/-- Entropy controls trace purity from below for the actual mixture
of a nonempty list of pairings. -/
theorem exp_neg_entropy_le_purity {s : Finset (Perm I)} (hs : s.Nonempty) :
    Real.exp (-entropy D s (fun _ => 1 / (s.card : ℝ))) ≤ purity D s := by
  let w := fun _ : Perm I => 1 / (s.card : ℝ)
  have hw : ∀ π ∈ s, 0 ≤ w π := fun _ _ => by unfold w; positivity
  have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
  have hs' : ∑ π ∈ s, w π = 1 := by simp [w, hn]
  let h := mixture_pos D s w
  have h1 := (trace_eigs h.1).symm.trans (mixture_trace D hw hs')
  refine (entropy_square _ h.eigenvalues_nonneg h1).trans_eq ?_
  rw [← trace_sq_eigs h.1]
  change ∑ u, (mixture D s w * mixture D s w) u u = purity D s
  simp_rw [Matrix.mul_apply, w, mixture_uniform]
  rfl


omit [Nonempty D] in
/-- Extend weights on a subfamily by zero. The spectral entropy depends
on the density matrix alone, so it stays the same after this change. -/
theorem entropy_extend {s t : Finset (Perm I)} (ht : t ⊆ s)
    {w : Perm I → ℝ} (hw : ∀ π ∈ t, 0 ≤ w π) :
    entropy D s (fun π => if π ∈ t then w π else 0) = entropy D t w := by
  have hw' (π) (_ : π ∈ s) : 0 ≤ (if π ∈ t then w π else 0) := by
    split
    · exact hw π ‹π ∈ t›
    · exact le_rfl
  have he : mixture D s (fun π => if π ∈ t then w π else 0) = mixture D t w := by
    ext u v
    rw [mixture_apply D hw', mixture_apply D hw]
    refine (sum_subset ht (f := fun π =>
      (if π ∈ t then w π else 0) * (bell π u.1 u.2 * bell π v.1 v.2))
      (fun π _ hn => by simp [hn])).symm.trans ?_
    exact sum_congr rfl fun π hπ => by rw [if_pos hπ]
  have h (M N : Matrix (Registers I D) (Registers I D) ℝ)
      (hM : M.IsHermitian) (hN : N.IsHermitian) (e : M = N) :
      hM.eigenvalues = hN.eigenvalues := by subst M; rfl
  unfold entropy
  rw [h _ _ (mixture_pos D s _).1 (mixture_pos D t _).1 he]

/-- An entropy cap for all mixtures of the family supplies a single
reciprocal-purity bound for every nonempty subfamily. -/
theorem purity_of_entropy {s : Finset (Perm I)} {b : ℝ}
    (hb : ∀ w : Perm I → ℝ, (∀ π ∈ s, 0 ≤ w π) → (∑ π ∈ s, w π) = 1 →
      entropy D s w ≤ b)
    (t : Finset (Perm I)) (ht : t ⊆ s) (hne : t.Nonempty) :
    1 ≤ Real.exp b * purity D t := by
  have hm : (t.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hne).ne'
  let w := fun _ : Perm I => 1 / (t.card : ℝ)
  have hw : ∀ π ∈ t, 0 ≤ w π := fun _ _ => by unfold w; positivity
  have hw' (π) (_ : π ∈ s) : 0 ≤ (if π ∈ t then w π else 0) := by
    split
    · exact hw π ‹π ∈ t›
    · exact le_rfl
  have hsum : (∑ π ∈ s, if π ∈ t then w π else 0) = 1 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ht]
    simp [w, hm]
  have hle := hb _ hw' hsum
  rw [entropy_extend D ht hw] at hle
  have h := (Real.exp_le_exp.mpr (neg_le_neg hle)).trans (exp_neg_entropy_le_purity D hne)
  exact (show (1 : ℝ) = Real.exp b * Real.exp (-b) by rw [← Real.exp_add, add_neg_cancel,
    Real.exp_zero]).trans_le (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)

end
end Distinctions.Observer.Pairing
