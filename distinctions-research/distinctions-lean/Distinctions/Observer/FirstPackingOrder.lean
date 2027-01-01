module

public import Distinctions.Observer.FirstPackingArc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-!
# Sorting the histories before testing them

The pulse angles are defined up to an integer turn. The absolute sine
of their difference survives that ambiguity. Inside the chosen arc it
is at least twice the gap, and the ordered gaps add.
-/

noncomputable section
namespace Distinctions.Observer.FirstPacking

open Finset Real

theorem sine {N i j : ℕ} (hi : arc i ≤ 1/4) (hj : arc j ≤ 1/4) :
    2 * |arc i - arc j| ≤ |sin (π * (phase N i - phase N j))| := by
  let t : ℤ := (j:ℤ) - i + ⌊(j:ℝ)*(√5-2)⌋ - ⌊(i:ℝ)*(√5-2)⌋
  have he : π * (phase N i - phase N j) = π * (arc j - arc i) + t * π := by
    unfold phase arc t Int.fract
    push_cast
    ring
  have hc : |arc j - arc i| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith [arc_nonneg i,arc_nonneg j]
  have hu : |π * (arc j - arc i)| ≤ π/2 := by
    rw [abs_mul,abs_of_pos pi_pos,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hc pi_pos.le
  have ht : |(-1:ℝ)^t| = 1 := by
    rw [← Real.norm_eq_abs,norm_zpow,norm_neg,norm_one,one_zpow]
  rw [he,sin_add_int_mul_pi,abs_mul,ht,one_mul]
  apply le_trans _ (mul_abs_le_abs_sin hu)
  rw [abs_mul,abs_of_pos pi_pos,abs_sub_comm (arc i),← mul_assoc,div_mul_cancel₀ _ pi_pos.ne']

theorem ordered (N : ℕ) :
    ∃ f : Fin (indices N).card → ℕ, (∀ i, f i < N ∧ arc (f i) ≤ 1/4) ∧
      StrictMono (fun i => arc (f i)) := by
  classical
  have hi : Set.InjOn arc (indices N) := by
    intro i hi j hj he
    by_contra hn
    have h := gap (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) hn
    norm_num [he] at h
  let s := (indices N).image arc
  have hc : s.card = (indices N).card := card_image_iff.mpr hi
  have hm (i) := mem_image.mp (s.orderEmbOfFin_mem hc i)
  choose f hf using hm
  refine ⟨f,fun i => ?_,?_⟩
  · simpa only [indices,mem_filter,mem_range] using (hf i).1
  · simp only [fun i => (hf i).2]
    exact (s.orderEmbOfFin hc).strictMono

private theorem accumulate {m : ℕ} (x : Fin m → ℝ) (h : ∀ i j, i < j → 1 ≤ x j - x i) :
    Monotone (fun i => x i - (i.val:ℝ)) := by
  cases m with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    rw [Fin.monotone_iff_le_succ]
    intro i
    have ha := h i.castSucc i.succ (Fin.castSucc_lt_succ i)
    simp only [Fin.val_succ,show (i.castSucc).val = i.val from rfl,Nat.cast_succ]
    linarith

variable {m N : ℕ} {f : Fin m → ℕ}

theorem separation (hf : ∀ i, f i < N ∧ arc (f i) ≤ 1/4)
    (hs : StrictMono (fun i => arc (f i))) (i j : Fin m) :
    ((i.val - j.val + (j.val - i.val) : ℕ) : ℝ) ≤
      3*N*|sin (π*(phase N (f i)-phase N (f j)))| := by
  let x (k : Fin m) := 6 * (N:ℝ) * arc (f k)
  have he (a b : Fin m) (hab : a < b) : 1 ≤ x b - x a := by
    have hl : arc (f a) < arc (f b) := hs hab
    have hn : f b ≠ f a := fun h => hl.ne (congrArg arc h.symm)
    have hu := gap (hf b).1 (hf a).1 hn
    rw [abs_of_pos (sub_pos.mpr hl),mul_sub] at hu
    exact hu
  have h := accumulate x he
  have hd : ((i.val - j.val + (j.val - i.val) : ℕ) : ℝ) ≤
      6*N*|arc (f i) - arc (f j)| := by
    rcases le_total i j with hle|hle
    · rw [Nat.sub_eq_zero_of_le hle,zero_add,Nat.cast_sub hle,
        abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hs.monotone hle)),mul_sub]
      have hm := h hle
      simp only [x] at hm
      linarith only [hm]
    · rw [Nat.sub_eq_zero_of_le hle,add_zero,Nat.cast_sub hle,
        abs_of_nonneg (sub_nonneg.mpr (hs.monotone hle)),mul_sub]
      have hm := h hle
      simp only [x] at hm
      linarith only [hm]
  have hu := mul_le_mul_of_nonneg_left (sine (N := N) (hf i).2 (hf j).2) (Nat.cast_nonneg N)
  linarith only [hu,hd]

end Distinctions.Observer.FirstPacking
