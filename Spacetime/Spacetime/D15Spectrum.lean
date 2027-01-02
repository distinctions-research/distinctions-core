module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Two different spectral decompositions occur in the renewal proof.
The signed roots a,b belong to 3h/2. The d below belong to the
compressed kernel D, not to h. -/
namespace Honeycomb15.Spectrum

noncomputable def cost (a b : ℝ) : ℝ :=
  (a^2+b^2)/2 - 2*(a^2*b^2/(a^2+b^2))

/-- Signed roots can differ even when their squares agree.
The (0,0) contribution is zero by division in the field. -/
theorem pairEstimate {a b : ℝ} (ha : a^2 ≤ 9/4) (hb : b^2 ≤ 9/4) :
    (a^2-b^2)^2 / 9 ≤ cost a b ∧ cost a b ≤ (a-b)^2 := by
  by_cases h : a^2+b^2 = 0
  · have sa : a^2 = 0 := by linarith only [h,sq_nonneg a,sq_nonneg b]
    have sb : b^2 = 0 := by linarith only [sa,h]
    simp [cost, sq_eq_zero_iff.mp sa, sq_eq_zero_iff.mp sb]
  have pos : 0 < a^2+b^2 := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h)
  have eq : cost a b * (a^2+b^2) = (a^2-b^2)^2/2 := by
    unfold cost
    rw [sub_mul, mul_assoc 2, div_mul_cancel₀ _ h]
    ring
  constructor
  · apply le_of_mul_le_mul_right _ pos
    rw [eq]
    have p : 0 ≤ (a^2-b^2)^2*(9-2*(a^2+b^2)) :=
      mul_nonneg (sq_nonneg _) (by linarith only [ha,hb])
    linarith only [p]
  · apply le_of_mul_le_mul_right _ pos
    rw [eq]
    linarith only [sq_nonneg ((a-b)^2)]

/-- Functional calculus on the compressed operator. -/
theorem transfer {d : ℝ} (lo : 0 ≤ d) (hi : d ≤ 1/2) :
    1-2*d ≤ 1 - d/(1-d) ∧ 1 - d/(1-d) ≤ 2*(1-2*d) := by
  have pos : 0 < 1-d := by linarith only [hi]
  have eq : (1 - d/(1-d))*(1-d) = 1-2*d := by
    rw [sub_mul, div_mul_cancel₀ _ pos.ne']
    ring
  constructor
  · apply le_of_mul_le_mul_right _ pos
    rw [eq]
    linarith only [mul_nonneg lo (show 0 ≤ 1-2*d by linarith only [hi])]
  · apply le_of_mul_le_mul_right _ pos
    rw [eq]
    linarith only [sq_nonneg (1-2*d)]

/-- Finite energy comparison from spectral expansions and two local
commutator estimates. No eigenbasis correspondence is required. -/
theorem sandwich {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b w : ι → ℝ) (d m : κ → ℝ) {L : ℝ}
    (ha : ∀ i, (a i)^2 ≤ 9/4) (hb : ∀ i, (b i)^2 ≤ 9/4)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ j, 0 ≤ m j)
    (hd : ∀ j, 0 ≤ d j ∧ d j ≤ 1/2)
    (lower : L / 8 ≤ ∑ i, ((a i)^2-(b i)^2)^2 * w i)
    (upper : (∑ i, (a i-b i)^2 * w i) ≤ L/2)
    (twoBases : (∑ i, cost (a i) (b i) * w i) = ∑ j, (1-2*d j) * m j) :
    L/72 ≤ (∑ j, (1 - d j/(1-d j))*m j) ∧
      (∑ j, (1 - d j/(1-d j))*m j) ≤ L := by
  constructor
  · calc
      _ = (L/8) / 9 := by ring
      _ ≤ (∑ i, ((a i)^2-(b i)^2)^2 * w i) / 9 :=
        div_le_div_of_nonneg_right lower (by norm_num)
      _ ≤ ∑ i, cost (a i) (b i) * w i := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (pairEstimate (ha i) (hb i)).1 (hw i)
      _ = _ := twoBases
      _ ≤ _ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (transfer (hd j).1 (hd j).2).1 (hm j))
  · calc
      _ ≤ ∑ j, 2*(1-2*d j)*m j := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (transfer (hd j).1 (hd j).2).2 (hm j))
      _ = 2 * ∑ i, cost (a i) (b i) * w i := by
        rw [twoBases, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ 2 * ∑ i, (a i-b i)^2*w i := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_right (pairEstimate (ha i) (hb i)).2 (hw i))) (by norm_num)
      _ ≤ _ := by linarith only [upper]

/-- Positive compressed remainder for truncating the Neumann
expansion. The second factorization is convenient for diagonal moments. -/
theorem tail {x y : ℝ} (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) :
    0 ≤ x*y/(x+y) * (1-(x+y)/2)^(n+1) ∧
    x*y/(x+y) * (1-(x+y)/2)^(n+1) ≤
      (x+y)/4 * ((1-x/2)^n * (1-y/2)^n) := by
  have a : 0 ≤ 1-(x+y)/2 := by linarith only [hx',hy']
  have b : 1-(x+y)/2 ≤ 1 := by linarith only [hx,hy]
  have c : 1-(x+y)/2 ≤ (1-x/2)*(1-y/2) := by linarith only [mul_nonneg hx hy]
  have f : x*y/(x+y) ≤ (x+y)/4 := by
    rcases (add_nonneg hx hy).eq_or_lt with e|p
    · rw [← e]; simp
    · apply (div_le_iff₀ p).mpr
      linarith only [sq_nonneg (x-y)]
  have t : 0 ≤ x*y/(x+y) := div_nonneg (mul_nonneg hx hy) (add_nonneg hx hy)
  refine ⟨mul_nonneg t (pow_nonneg a _), ?_⟩
  apply mul_le_mul f _ (pow_nonneg a _) (by linarith only [hx,hy])
  rw [pow_succ, ← mul_pow]
  exact le_trans (mul_le_of_le_one_right (pow_nonneg a _) b) (pow_le_pow_left₀ a c n)

#print axioms pairEstimate
#print axioms transfer
#print axioms sandwich
#print axioms tail
end Honeycomb15.Spectrum
