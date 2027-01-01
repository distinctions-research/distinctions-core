module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Distinctions.Core.FiniteMatrixQuantum

@[expose] public section

/-!
# Which pairs of reset targets can coexist?

Write the cross matrix in the two local bases supplied by the competing
reset targets. In a nonorthogonal basis a partial trace contracts against
the inverse Gram matrix. Each such contraction here has only one possible
nonzero summand. That summand identifies the local overlap.

The input data are the two cross-site zero patterns, both vanishing
partial traces and a nonzero cross matrix. The derivation of these tests
from a repeated-interaction protocol is separate.
-/

noncomputable section
namespace Distinctions.Observer.ResetAlternatives
open Matrix FiniteMatrixQuantum

abbrev Bit := Fin 2
abbrev PairOp := Op (Bit × Bit)

/-- The two diagonal entries are one because both targets have unit norm. -/
def gram (z : ℂ) : Op Bit := !![1, z; star z, 1]

private theorem gram_zero : gram 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram, one_apply]

/-- The maps a and b index the target rays for the two laws.
A site with distinct targets uses the identity. A common target is the
first basis vector and uses the constant map to zero. -/
structure Cross (a b : Bit → Bit) (M : PairOp) : Prop where
  first : ∀ s t : Bit, s ≠ t → ∀ i j, M (a s, j) (i, b t) = 0
  second : ∀ s t : Bit, s ≠ t → ∀ i j, M (i, b s) (a t, j) = 0

/-- Trace over the first site in the chosen local basis. -/
def traceA (z : ℂ) (M : PairOp) : Op Bit :=
  Matrix.of fun j l => ∑ i, ∑ k, (gram z)⁻¹ k i * M (i,j) (k,l)

/-- Trace over the second site in the chosen local basis. -/
def traceB (z : ℂ) (M : PairOp) : Op Bit :=
  Matrix.of fun i k => ∑ j, ∑ l, (gram z)⁻¹ l j * M (i,j) (k,l)

/-- For a fixed pair of external indices let T be the corresponding
block in orthonormal coordinates. Replacing the local basis by the
columns of U gives the block Uᴴ T U. This identity recovers its trace. -/
theorem block_trace {z : ℂ} (U T : Op Bit) (hu : U.det ≠ 0)
    (hg : Uᴴ * U = gram z) :
    ∑ i, ∑ k, (gram z)⁻¹ k i * (Uᴴ * T * U) i k = T.trace := by
  have h : IsUnit U.det := isUnit_iff_ne_zero.mpr hu
  have hh : IsUnit Uᴴ.det := by rw [det_conjTranspose]; exact h.star
  have he : (gram z)⁻¹ * (Uᴴ * T * U) = U⁻¹ * T * U := by
    rw [← hg, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_right _ _ hh]
  rw [Finset.sum_comm]
  change ((gram z)⁻¹ * (Uᴴ * T * U)).trace = _
  rw [he, trace_mul_cycle, Matrix.mul_nonsing_inv _ h, Matrix.one_mul]

private theorem inv_zero {z : ℂ} (hz : (gram z).det ≠ 0) (i j : Bit)
    (h : (gram z)⁻¹ i j = 0) : i ≠ j ∧ z = 0 := by
  rw [inv_def, Ring.inverse_eq_inv, smul_apply, smul_eq_mul] at h
  have he := (mul_eq_zero.mp h).resolve_left (inv_ne_zero hz)
  rw [adjugate_fin_two] at he
  fin_cases i <;> fin_cases j <;> simp [gram] at he ⊢ <;> assumption

private theorem isolate (f : Bit → Bit → ℂ) (s t : Bit)
    (h : ∑ i, ∑ j, f i j = 0)
    (h₁ : ∀ i, i ≠ s → ∀ j, f i j = 0)
    (h₂ : ∀ j, j ≠ t → f s j = 0) : f s t = 0 := by
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)
    (fun i _ hi => Finset.sum_eq_zero fun j _ => h₁ i hi j),
    Finset.sum_eq_single_of_mem t (Finset.mem_univ _) (fun j _ hj => h₂ j hj)] at h
  exact h

/-- Every nonzero entry exchanges the two different indices, and both
local overlaps must vanish. -/
theorem support {M : PairOp} {a b : ℂ} (ha : (gram a).det ≠ 0)
    (hb : (gram b).det ≠ 0) (hc : Cross id id M)
    (hA : traceA a M = 0) (hB : traceB b M = 0)
    {i j k l : Bit} (hm : M (i,j) (k,l) ≠ 0) :
    i = l ∧ j = k ∧ i ≠ j ∧ a = 0 ∧ b = 0 := by
  have hil : i = l := Classical.byContradiction fun h => hm (hc.first i l h k j)
  have hjk : j = k := Classical.byContradiction fun h => hm (hc.second j k h i l)
  subst l
  subst k
  have u := isolate (fun r s => (gram a)⁻¹ s r * M (r,j) (s,i)) i j
    (congrArg (fun N : Op Bit => N j i) hA)
    (fun r hr s => mul_eq_zero.mpr (.inr (hc.first r i hr s j)))
    (fun s hs => mul_eq_zero.mpr (.inr (hc.second j s (Ne.symm hs) i i)))
  have v := isolate (fun r s => (gram b)⁻¹ s r * M (i,r) (j,s)) j i
    (congrArg (fun N : Op Bit => N i j) hB)
    (fun r hr s => mul_eq_zero.mpr (.inr (hc.second r j hr i s)))
    (fun s hs => mul_eq_zero.mpr (.inr (hc.first i s (Ne.symm hs) j j)))
  have ua := inv_zero ha j i ((mul_eq_zero.mp u).resolve_right hm)
  have vb := inv_zero hb i j ((mul_eq_zero.mp v).resolve_right hm)
  exact ⟨rfl, rfl, vb.1, ua.2, vb.2⟩

/-- If both sites change, the two local bases must both be orthogonal. -/
theorem both_orthogonal {M : PairOp} {a b : ℂ} (ha : (gram a).det ≠ 0)
    (hb : (gram b).det ≠ 0) (hc : Cross id id M)
    (hA : traceA a M = 0) (hB : traceB b M = 0) (hm : M ≠ 0) :
    a = 0 ∧ b = 0 := by
  by_contra h
  apply hm
  ext ⟨i,j⟩ ⟨k,l⟩
  exact Classical.byContradiction fun he => h (support ha hb hc hA hB he).2.2.2

private theorem other (i : Bit) : ∃ j : Bit, j ≠ i := by
  fin_cases i
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

/-- A shared first target leaves only the complementary block.
Tracing over that first site kills the block. -/
theorem common_first {M : PairOp} (hc : Cross (fun _ => 0) id M)
    (hA : traceA 0 M = 0) : M = 0 := by
  have row (j k l : Bit) : M (0,j) (k,l) = 0 := by
    obtain ⟨s,hs⟩ := other l
    exact hc.first s l hs k j
  have col (i j l : Bit) : M (i,j) (0,l) = 0 := by
    obtain ⟨t,ht⟩ := other j
    exact hc.second j t (Ne.symm ht) i l
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases k
  · exact row _ _ _
  · exact row _ _ _
  · exact col _ _ _
  · have h : ∑ i, ∑ k, (gram 0)⁻¹ k i * M (i,j) (k,l) = 0 :=
      congrArg (fun N : Op Bit => N j l) hA
    simpa [gram_zero, Fin.sum_univ_two, row] using h

/-- Exchanging the two sites exchanges the two cross-site tests. -/
theorem common_second {M : PairOp} (hc : Cross id (fun _ => 0) M)
    (hB : traceB 0 M = 0) : M = 0 := by
  let N : PairOp := Matrix.of fun p q => M p.swap q.swap
  have he : N = 0 := common_first
    ⟨fun s t h i j => hc.second s t h j i, fun s t h i j => hc.first s t h j i⟩ hB
  ext ⟨i,j⟩ ⟨k,l⟩
  exact congrArg (fun L : PairOp => L (j,i) (l,k)) he

/-- A singular Gram matrix means that the two normalized targets have
the same ray. Use its orthogonal complement to complete the basis. -/
def indices (z : ℂ) : Bit → Bit :=
  if (gram z).det = 0 then fun _ => 0 else id

/-- The overlap of the chosen basis rays, including the shared-target case. -/
def overlap (z : ℂ) : ℂ := if (gram z).det = 0 then 0 else z

/-- The two laws differ on at least one site. The tests are expressed
in the basis chosen separately at each site. -/
def Compatible (a b : ℂ) : Prop :=
  ((gram a).det ≠ 0 ∨ (gram b).det ≠ 0) ∧
  ∃ M, M ≠ 0 ∧ Cross (indices a) (indices b) M ∧
    traceA (overlap a) M = 0 ∧ traceB (overlap b) M = 0

/-- Even allowing a shared target, compatibility forces two orthogonal pairs. -/
theorem pair_orthogonal {a b : ℂ} (h : Compatible a b) : a = 0 ∧ b = 0 := by
  obtain ⟨hd,M,hm,hc,hA,hB⟩ := h
  by_cases ha : (gram a).det = 0
  · have hb := hd.resolve_left (not_not.mpr ha)
    simp only [indices, overlap, if_pos ha, if_neg hb] at hc hA
    exact (hm (common_first hc hA)).elim
  by_cases hb : (gram b).det = 0
  · simp only [indices, overlap, if_neg ha, if_pos hb] at hc hB
    exact (hm (common_second hc hB)).elim
  simp only [indices, overlap, if_neg ha, if_neg hb] at hc hA hB
  exact both_orthogonal ha hb hc hA hB hm

/-- Orthogonal pairs suffice for the matrix tests. This converse concerns
only those tests, leaving the construction of a controller separate. -/
theorem compatible_iff {a b : ℂ} : Compatible a b ↔ a = 0 ∧ b = 0 := by
  refine ⟨pair_orthogonal, ?_⟩
  rintro ⟨rfl,rfl⟩
  have hn : (gram 0).det ≠ 0 := by simp [gram_zero]
  let M : PairOp := Matrix.of fun p q =>
    if p.1 = 0 ∧ p.2 = 1 ∧ q.1 = 1 ∧ q.2 = 0 then 1 else 0
  refine ⟨.inl hn,M,?_,?_,?_,?_⟩
  · intro h
    have h' := congrArg (fun L : PairOp => L (0,1) (1,0)) h
    simp [M] at h'
  · simp only [indices, if_neg hn]
    constructor <;> intro s t h i j <;> fin_cases s <;> fin_cases t <;> simp_all [M]
  · ext i j
    simp [traceA, overlap, hn, gram_zero, Fin.sum_univ_two, one_apply, M]
  · ext i j
    simp [traceB, overlap, hn, gram_zero, Fin.sum_univ_two, one_apply, M]

/-- Each pair may have a different witness matrix in its own local
coordinates. The target columns at the first site are normalized.
No finiteness hypothesis is needed on the family of laws. -/
theorem at_most_two {ι : Type*} (A B : Matrix Bit ι ℂ)
    (hunit : ∀ i, (Aᴴ * A) i i = 1)
    (tests : ∀ i j, i ≠ j → Compatible ((Aᴴ * A) i j) ((Bᴴ * B) i j)) :
    Cardinal.mk ι ≤ 2 := by
  classical
  suffices ∀ s : Finset ι, s.card ≤ 2 by simpa using Cardinal.card_le_of this
  intro s
  let U : Matrix Bit s ℂ := Matrix.of fun i j => A i j.val
  have he : Uᴴ * U = 1 := by
    ext i j
    change (Aᴴ * A) i.val j.val = (1 : Matrix s s ℂ) i j
    rw [Matrix.one_apply]
    split
    · subst j
      exact hunit _
    · rename_i h
      exact (pair_orthogonal (tests i.val j.val (fun h' => h (Subtype.ext h')))).1
  have hr := (Matrix.rank_mul_le_left Uᴴ U).trans Uᴴ.rank_le_card_width
  rw [he, Matrix.rank_one] at hr
  simpa [Bit] using hr

end Distinctions.Observer.ResetAlternatives
