module

public import Distinctions.Front.Scaling

@[expose] public section

/-!
# Additive archives with no geometry on the slot set

A finite decomposition of the identity supplies the amplitude blocks.
A nonzero block of a command can change any k slots, including a choice
that depends on the ordered pair of labels. A scalar tally can be a
different function of the symbol at each slot.
-/
noncomputable section
namespace Distinctions.Front
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι S Ω : Type*} [Fintype ι] [Fintype S]

def cut (P : ι → E →L[ℝ] E) (M : ι → ℝ) (p : ℝ) : Set E :=
  {x | ∀ i, p < M i → P i x = 0}

variable {P : ι → E →L[ℝ] E} {A : E →L[ℝ] E} {M : ι → ℝ}

/-- The amplitude kernel is represented by its operator-valued blocks.
Only resolution of identity is needed, even for nonorthogonal blocks. -/
theorem block_jump (hp : ∀ x, ∑ i, P i x = x) {k : ℝ}
    (h : ∀ i j, (P i).comp (A.comp (P j)) ≠ 0 → M i - M j ≤ k) :
    Jump (cut P M) A k := by
  intro p x hx i hi
  rw [← hp x, map_sum, map_sum]
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : p < M j
  · rw [hx j hj, map_zero, map_zero]
  · have hz : (P i).comp (A.comp (P j)) = 0 := by
      by_contra hne
      linarith [h i j hne]
    exact DFunLike.congr_fun hz x

theorem block_detector {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hp : ∀ x, ∑ i, P i x = x) {D : E →L[ℝ] Y} {q : ℝ}
    (h : ∀ i, M i < q → D.comp (P i) = 0) : Beyond (cut P M) D q := by
  intro p ht x hx
  rw [← hp x,map_sum]
  refine sum_eq_zero fun i _ => ?_
  rcases lt_or_ge p (M i) with hi|hi
  · rw [hx i hi,map_zero]
  · exact DFunLike.congr_fun (h i (hi.trans_lt ht)) x

def tally (w : S → Ω → ℝ) (u : S → Ω) : ℝ := ∑ a, w a (u a)

theorem tally_le {w : S → Ω → ℝ} {u v : S → Ω} {d : ℝ} (hd : 0 ≤ d)
    (hw : ∀ a x y, w a x - w a y ≤ d) {k : ℕ} {s : Finset S}
    (hs : s.card ≤ k) (he : ∀ a ∉ s, u a = v a) :
    tally w u - tally w v ≤ (k:ℝ)*d := by
  classical
  rw [tally, tally, ← sum_sub_distrib]
  have hh : ∑ a, (w a (u a) - w a (v a)) = ∑ a ∈ s, (w a (u a) - w a (v a)) := by
    symm
    refine sum_subset (subset_univ s) fun a _ ha => ?_
    rw [he a ha,sub_self]
  rw [hh]
  calc
    _ ≤ ∑ _ ∈ s, d := sum_le_sum fun a _ => hw a _ _
    _ = (s.card:ℝ)*d := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hd

/-- Uniform jump size from sparsity in the number of slots acted upon.
The slots need no metric, no ordering, and no fixed interaction graph. -/
theorem archive_jump (hp : ∀ x, ∑ i, P i x = x)
    (label : ι → S → Ω) (w : S → Ω → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hw : ∀ a x y, w a x - w a y ≤ d) {k : ℕ}
    (h : ∀ i j, (P i).comp (A.comp (P j)) ≠ 0 →
      ∃ s : Finset S, s.card ≤ k ∧ ∀ a ∉ s, label i a = label j a) :
    Jump (cut P (fun i => tally w (label i))) A ((k:ℝ)*d) := by
  refine block_jump hp fun i j hij => ?_
  obtain ⟨_,hs,he⟩ := h i j hij
  exact tally_le hd hw hs he

end Distinctions.Front
