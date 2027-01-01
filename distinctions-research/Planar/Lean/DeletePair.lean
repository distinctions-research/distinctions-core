import Deletion

/-!
# Removing a concrete pair of vertices

The exceptional point has index none. Counting ordered costs with diagonal
one gives the convention of E and Optimal. The proof reindexes the surviving
points by a finite ordinal and exhibits a strict competitor.
-/

open Finset
noncomputable section
namespace Distinctions

abbrev Split (q : ℕ) := Option (Fin q ⊕ Fin q)

def leftPt {q : ℕ} (i : Fin q) : Split q := some (.inl i)
def rightPt {q : ℕ} (i : Fin q) : Split q := some (.inr i)

theorem sum_split {q : ℕ} (f : Split q → ℝ) :
    (∑ i, f i) = f none + (∑ i : Fin q, f (leftPt i)) + (∑ i : Fin q, f (rightPt i)) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, add_assoc]
  rfl

/-- The charge of the surviving subframe is bounded by optimality, even
when it arrives indexed by an arbitrary finite subset. -/
private theorem optimal_subframe {q : ℕ} {p : ℝ} {ι : Type*}
    (opt : Optimal q p) (x y : ι → ℝ) (hu : ∀ i, (x i)^2 + (y i)^2 = 1)
    (s : Finset ι) (hs : s.card = 2*q+1) :
    (q:ℝ)^2 + (q+1:ℝ)^2 ≤
      ∑ i ∈ s, ∑ j ∈ s, |x i*x j + y i*y j| ^ p := by
  let e := (Finset.equivFinOfCardEq hs).symm
  let z := fun i => (e i).val
  have reindex (f : ι → ℝ) :
      (∑ i, f (z i)) = ∑ i ∈ s, f i := by
    exact (e.sum_comp (fun j => f j.val)).trans
      (s.sum_subtype (p := fun j => j ∈ s) (fun _ => Iff.rfl) f).symm
  have h := opt (fun i => x (z i)) (fun i => y (z i)) (fun i => hu (z i))
  unfold E at h
  have hsum : (∑ i, ∑ j, |x (z i)*x (z j) + y (z i)*y (z j)| ^ p) =
      ∑ i ∈ s, ∑ j ∈ s, |x i*x j + y i*y j| ^ p := by
    rw [← reindex (fun i => ∑ j ∈ s, |x i*x j + y i*y j| ^ p)]
    exact sum_congr rfl fun i _ =>
      reindex (fun j => |x (z i)*x j + y (z i)*y j| ^ p)
  exact h.trans_eq hsum

private theorem pair_erasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) (ws : ∀ i j, w i j = w j i) (wd : ∀ i, w i i = 1)
    (i j : ι) (hne : j ≠ i) :
    let s := (univ.erase i).erase j
    (∑ a ∈ s, ∑ b ∈ s, w a b) =
      (∑ a, ∑ b, w a b) - 2*((∑ a, w i a) + (∑ b, w j b) - w i j - 1) := by
  have hi : i ∈ (univ : Finset ι) := mem_univ _
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hne, mem_univ _⟩
  have sw (a : ι) : (∑ b, w b a) = ∑ b, w a b :=
    sum_congr rfl fun b _ => ws b a
  dsimp only
  simp only [sum_erase_eq_sub hj, sum_erase_eq_sub hi, sum_sub_distrib]
  rw [sw i, sw j, wd i, wd j, ws j i]
  ring

private theorem block_tie {q : ℕ} (w : Split q → Split q → ℝ)
    (ws : ∀ i j, w i j = w j i) (wd : ∀ i, w i i = 1)
    (htie : (∑ i, ∑ j, w i j) = (q:ℝ)^2 + (q+1:ℝ)^2) :
    ((∑ i : Fin q, ∑ j : Fin q, w (leftPt i) (leftPt j)) +
      (∑ i : Fin q, ∑ j : Fin q, w (rightPt i) (rightPt j)))/2 +
      (∑ i : Fin q, ∑ j : Fin q, w (leftPt i) (rightPt j)) +
      (∑ i : Fin q, w (leftPt i) none) +
      (∑ i : Fin q, w (rightPt i) none) = (q:ℝ)^2 + q := by
  have cross : (∑ i : Fin q, ∑ j : Fin q, w (rightPt i) (leftPt j)) =
      (∑ i : Fin q, ∑ j : Fin q, w (leftPt i) (rightPt j)) := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => ws _ _
  simp only [sum_split, sum_add_distrib, wd none] at htie
  rw [cross] at htie
  have h0 (j : Fin q) : w none (leftPt j) = w (leftPt j) none := ws _ _
  have h1 (j : Fin q) : w none (rightPt j) = w (rightPt j) none := ws _ _
  simp only [h0,h1] at htie
  linarith only [htie]

/-- A pair of equal-sized groups and one exceptional point. The hypothesis
hd permits rotation of the doubled coordinates independently of the original
frame, and the axial convention has the left group's first coordinates
nonnegative and the right group's nonpositive in the intended application.
A tie with the stated transverse gap disproves optimality two sizes down. -/
theorem deletion_suboptimal {q : ℕ} (hq : 3 ≤ q) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (x y a b : Split q → ℝ) (hu : ∀ i, (x i)^2 + (y i)^2 = 1)
    (hd : ∀ i j, 1 + a i * a j + b i * b j = 2*(x i*x j + y i*y j)^2)
    (htie : (∑ i, ∑ j, |x i*x j + y i*y j| ^ p) = (q:ℝ)^2 + (q+1:ℝ)^2)
    {D : ℝ} (hD : 0 ≤ D)
    (hDef : D = 2*(q:ℝ) - (∑ i : Fin q, a (leftPt i)) + (∑ i : Fin q, a (rightPt i)))
    (hgap : 12/5*D < ((∑ i : Fin q, b (leftPt i)) + (∑ i : Fin q, b (rightPt i)))^2) :
    ¬ Optimal (q-1) p := by
  let w := fun (i j : Split q) => |x i*x j + y i*y j| ^ p
  have ws (i j) : w i j = w j i := by
    dsimp only [w]
    rw [mul_comm (x i) (x j), mul_comm (y i) (y j)]
  have wd (i) : w i i = 1 := by
    dsimp only [w]
    rw [← sq, ← sq, hu, abs_one, Real.one_rpow]
  have hw (i j) : 1 + a i * a j + b i * b j ≤ 2 * w i j := by
    let d := x i*x j + y i*y j
    have h1 : |d| ≤ 1 := by
      have hmul := congrArg₂ (fun r s : ℝ => r*s) (hu i) (hu j)
      dsimp only at hmul
      have hsq : d^2 ≤ 1 := by
        dsimp only [d]
        linarith only [hmul, sq_nonneg (x i*y j - y i*x j)]
      exact abs_le.mpr ⟨by linarith only [hsq, sq_nonneg (d+1)],
        by linarith only [hsq, sq_nonneg (d-1)]⟩
    have low := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg d) h1 hp.le hp2
    rw [Real.rpow_two, sq_abs] at low
    rw [hd]
    exact mul_le_mul_of_nonneg_left low (by norm_num)
  obtain ⟨i,j,hs⟩ := deletion_from_edges hq
    (fun i => a (leftPt i)) (fun i => b (leftPt i))
    (fun j => a (rightPt j)) (fun j => b (rightPt j))
    (fun i => w (leftPt i) none) (fun j => w (rightPt j) none)
    (fun i k => w (leftPt i) (leftPt k)) (fun j k => w (rightPt j) (rightPt k))
    (fun i j => w (leftPt i) (rightPt j))
    (fun i j => hw _ _) (fun i j => hw _ _) (fun i j => hw _ _)
    (block_tie w ws wd htie) hD hDef hgap
  have hsave : 2*(q:ℝ) - 1 < (∑ z, w (leftPt i) z) + (∑ z, w (rightPt j) z)
      - w (leftPt i) (rightPt j) - 2 := by
    rw [sum_split, sum_split (fun z => w (rightPt j) z)]
    have hv (k : Fin q) : w (rightPt j) (leftPt k) = w (leftPt k) (rightPt j) := ws _ _
    simp only [hv]
    linarith only [hs]
  intro opt
  have hne : rightPt j ≠ leftPt i := by simp [rightPt, leftPt]
  let s := (univ.erase (leftPt i)).erase (rightPt j)
  have hsize : s.card = 2*(q-1)+1 := by
    dsimp only [s]
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne, mem_univ _⟩), card_erase_of_mem (mem_univ _)]
    simp only [card_univ, Split, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  have smaller : (((q-1 : ℕ):ℝ)^2 + ((q-1 : ℕ)+1:ℝ)^2) ≤
      ∑ a ∈ s, ∑ b ∈ s, w a b :=
    optimal_subframe opt x y hu s hsize
  have hh := pair_erasure w ws wd (leftPt i) (rightPt j) hne
  dsimp only at hh
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at smaller
  change (∑ i, ∑ j, w i j) = _ at htie
  dsimp only [s] at smaller
  linarith only [smaller, hh, htie, hsave]

end Distinctions
