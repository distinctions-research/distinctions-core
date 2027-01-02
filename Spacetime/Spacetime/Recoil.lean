module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.Ring

/-!
# Recoil in a two-job exchange

ReturnHome X, pages 22–24. The second section treats the spin selection
rule for any number of slots. The computational input is a common
two-row branching label on the unchanged slots. The argument that
permutation symmetry of a nonzero transition supplies such a label
is external to these theorems.

For two slots per side with opposite exchange
symmetries, compare the two possible pairings coherently. The pair
amplitude matrix includes any normalization of the prepared motion.
We compute the exact squared norm of the difference, with no choice of
Schmidt vectors, and characterize its zero set by matrix rank.

The two-pairing form of the leading amplitude is the input here. This
does not derive a Hamiltonian expansion or assert a measured trajectory.
-/

@[expose] public section
noncomputable section

namespace Recoil

open Matrix Finset
open scoped ComplexConjugate

variable {L R : Type*} [Fintype L] [Fintype R] (V : Matrix L R ℂ)

/-- Spatial coefficient of the antisymmetric combination of the two matchings. -/
def difference (i j : L) (a b : R) : ℂ :=
  V i a * V j b - V i b * V j a

/-- Squared norm in the four position registers, including all orderings. -/
def weight : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, Complex.normSq (difference V i j a b)

theorem weight_nonneg : 0 ≤ weight V :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem weight_eq_zero_iff :
    weight V = 0 ↔ ∀ i j a b, difference V i j a b = 0 := by
  unfold weight
  simp only [sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _),
    sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => Complex.normSq_nonneg _),
    sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _),
    sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),
    mem_univ, forall_true_left, Complex.normSq_eq_zero]

/-- A nonzero pivot factors the whole matrix if both routes always cancel.
Conversely, any surviving amplitude certifies a rank-two submatrix. -/
theorem cancellation_iff : weight V = 0 ↔ V.rank ≤ 1 := by
  rw [weight_eq_zero_iff]
  constructor
  · intro h
    by_cases z : ∀ i a, V i a = 0
    · have hz : V = 0 := Matrix.ext z
      simp [hz]
    push Not at z
    obtain ⟨j, b, hp⟩ := z
    have vf : V = vecMulVec (fun i => V i b) (fun a => V j a / V j b) := by
      ext i a
      simp only [vecMulVec_apply, ← mul_div_assoc, eq_div_iff hp]
      exact sub_eq_zero.mp (h i j a b)
    rw [vf]
    exact rank_vecMulVec_le _ _
  · intro h i j a b
    by_contra hd
    let W := V.submatrix ![i,j] ![a,b]
    have hw : W.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      exact hd
    have hr : W.rank ≤ 1 := le_trans (rank_submatrix_le V _ _) h
    rw [rank_of_det_ne_zero hw, Fintype.card_fin] at hr
    exact absurd hr (by decide)

/-- Sharp threshold including zero or one available mode on either side. -/
theorem weight_pos_iff : 0 < weight V ↔ 2 ≤ V.rank := by
  rw [lt_iff_le_and_ne, and_iff_right (weight_nonneg V), ne_comm, Ne, cancellation_iff]
  omega

omit [Fintype L] in
/-- Contract the right-hand coordinates at fixed left coordinates. -/
private theorem contract (i j : L) :
    (∑ a, ∑ b, (Complex.normSq (difference V i j a b) : ℂ)) =
      2 * ((V * Vᴴ) i i * (V * Vᴴ) j j - (V * Vᴴ) i j * (V * Vᴴ) j i) := by
  let G := V * Vᴴ
  have e : 2 * (G i i * G j j - G i j * G j i) =
      G i i * G j j + G j j * G i i - (G i j * G j i + G j i * G i j) := by ring
  rw [e]
  simp only [G, Matrix.mul_apply, conjTranspose_apply, sum_mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [difference, Complex.normSq_eq_conj_mul_self, map_sub, map_mul,
    Complex.star_def]
  ring

theorem gram_identity :
    (weight V : ℂ) = 2 * ((V * Vᴴ).trace ^ 2 - ((V * Vᴴ) * (V * Vᴴ)).trace) := by
  unfold weight
  simp only [Complex.ofReal_sum, contract]
  generalize V * Vᴴ = G
  simp only [Matrix.trace, diag_apply, sq, sum_mul_sum, Matrix.mul_apply]
  simp only [← sum_sub_distrib]
  simp only [mul_sum]

variable [DecidableEq L]

/-- Squared Schmidt coefficients including any zero eigenvalues. -/
def schmidtSq : L → ℝ := (isHermitian_mul_conjTranspose_self V).eigenvalues

private theorem trace_square {G : Matrix L L ℂ} (hG : G.IsHermitian) :
    (G * G).trace = ∑ i, (hG.eigenvalues i : ℂ) ^ 2 := by
  conv_lhs =>
    rw [hG.spectral_theorem, ← map_mul, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, sq]

/-- Exact exchange weight for arbitrary complex pair kernels, including
rectangular ones. A constant kernel has perfect destructive interference. -/
theorem schmidt_identity :
    weight V = 2 * ((∑ i, schmidtSq V i) ^ 2 - ∑ i, (schmidtSq V i) ^ 2) := by
  apply Complex.ofReal_injective
  have hg := isHermitian_mul_conjTranspose_self V
  rw [gram_identity, trace_square hg, hg.trace_eq_sum_eigenvalues]
  simp only [schmidtSq, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_sum, RCLike.ofReal_eq_complex_ofReal]


/-!
## Recoil count from a common branch

A two-row diagram on r slots with second row a labels spin r/2 − a.
This encoding keeps all parity conditions exact without half-integers.
For two jobs each of size r, the mismatch in their spins is |a−b|.
-/

def mismatch (a b : ℕ) := (a - b) + (b - a)

/-- Add h individual boxes to the two-row shape on m slots labelled c.
At each step, one can extend either row while respecting the row order. -/
def Extends (m c : ℕ) : ℕ → ℕ → Prop
  | 0, a => a = c ∧ 2 * c ≤ m
  | h + 1, a =>
    2 * a ≤ m + h + 1 ∧ ∃ p, Extends m c h p ∧ (a = p ∨ a = p + 1)

/-- Exact reachability under one-box branching, including the wall at spin zero. -/
theorem extends_iff (m c h a : ℕ) :
    Extends m c h a ↔ 2 * c ≤ m ∧ 2 * a ≤ m + h ∧ c ≤ a ∧ a ≤ c + h := by
  induction h generalizing a with
  | zero => rw [Extends]; omega
  | succ h ih =>
    rw [Extends]
    constructor
    · rintro ⟨_, p, hp, _⟩
      rw [ih] at hp
      omega
    · intro ha
      refine ⟨by omega, ?_⟩
      by_cases e : a = c
      · exact ⟨c, (ih c).mpr (by omega), Or.inl e⟩
      · exact ⟨a - 1, (ih _).mpr (by omega), Or.inr (by omega)⟩

/-- The exact threshold for a common restriction to the unchanged slots.
There is no condition on how the other h slots move. -/
theorem common_branch_iff {m h a b : ℕ} (ha : 2 * a ≤ m + h) (hb : 2 * b ≤ m + h) :
    (∃ c, Extends m c h a ∧ Extends m c h b) ↔ mismatch a b ≤ h := by
  unfold mismatch
  constructor
  · rintro ⟨c, ca, cb⟩
    rw [extends_iff] at ca cb
    omega
  · intro hk
    refine ⟨max a b - h, ?_⟩
    rw [extends_iff, extends_iff]
    omega

/-- Two-block spin addition rule. The first m slots carry spin m/2 − c,
the last h carry h/2 − d, and the combined spin is (m+h)/2 − a.
The last three inequalities express the triangle inequalities. -/
def Couples (m h c d a : ℕ) : Prop :=
  2 * c ≤ m ∧ 2 * d ≤ h ∧ c + d ≤ a ∧ a + c ≤ m + d ∧ a + d ≤ h + c

/-- At minimum recoil the excited block is symmetric (second row zero)
and the unchanged block has the mean spin of the two jobs. This also
constructs the common pair of labels, even when the mismatch is zero. -/
theorem minimum_labels {m h a b : ℕ} (ha : 2 * a ≤ m + h) (hb : 2 * b ≤ m + h)
    (hk : h = mismatch a b) (c d : ℕ) :
    Couples m h c d a ∧ Couples m h c d b ↔ c = min a b ∧ d = 0 := by
  unfold Couples
  unfold mismatch at hk
  omega

/-- Number of independent choices of the two h-subsets times the square
of the number of pairings respecting those choices. This count does not
replace the coherent sum of amplitudes within one pair of subsets. -/
theorem matching_count {r h : ℕ} (hr : h ≤ r) :
    r.choose h ^ 2 * (h.factorial * (r - h).factorial) ^ 2 = r.factorial ^ 2 := by
  rw [← mul_pow, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hr]

variable {ι : Type*} [DecidableEq ι]

/-- On one old half of size r, sets I and F give the excited slots at
the initial and final endpoints relative to a common reference mode. -/
def Compatible (r a b : ℕ) (I F : Finset ι) : Prop :=
  ∃ m c, m + (I ∪ F).card = r ∧ Extends m c (I ∪ F).card a ∧ Extends m c (I ∪ F).card b

theorem two_ended {r a b : ℕ} {I F : Finset ι} (h : Compatible r a b I F) :
    mismatch a b ≤ I.card + F.card := by
  obtain ⟨m, c, _, ca, cb⟩ := h
  have ha := ((extends_iff _ _ _ _).mp ca).2.1
  have hb := ((extends_iff _ _ _ _).mp cb).2.1
  exact le_trans ((common_branch_iff ha hb).mp ⟨c, ca, cb⟩) (card_union_le I F)

theorem from_rest {r a b : ℕ} {F : Finset ι} (h : Compatible r a b ∅ F) :
    mismatch a b ≤ F.card := by
  simpa using two_ended h

/-- Minimum final kinetic energy above rest on two old halves, given
a common branch on each half and a per-excitation lower bound.
The gap may depend on volume. -/
theorem kinetic_floor {r a b : ℕ} {S T : Finset ι} {gap : ℝ} (hg : 0 ≤ gap)
    (hS : Compatible r a b ∅ S) (hT : Compatible r b a ∅ T)
    (e f : ι → ℝ) (he : ∀ i ∈ S, gap ≤ e i) (hf : ∀ i ∈ T, gap ≤ f i) :
    2 * gap * mismatch a b ≤ (∑ i ∈ S, e i) + ∑ i ∈ T, f i := by
  have hs := from_rest hS
  have ht := from_rest hT
  rw [show mismatch b a = mismatch a b by unfold mismatch; omega] at ht
  calc
    _ = ((mismatch a b : ℝ) + mismatch a b) * gap := by ring
    _ ≤ ((S.card : ℝ) + T.card) * gap :=
      mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hs) (Nat.cast_le.mpr ht)) hg
    _ = (∑ _i ∈ S, gap) + ∑ _i ∈ T, gap := by simp [add_mul]
    _ ≤ _ := add_le_add (sum_le_sum he) (sum_le_sum hf)

end Recoil
