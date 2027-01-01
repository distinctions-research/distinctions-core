module

public import Distinctions.Observer.FirstCorner
public import Distinctions.Observer.PartnerChange

@[expose] public section

/-!
# One decision effect on two different histories

Take unnormalized branches of two damaged words. The common
decision effect can depend on the date but must act on both vectors
in this comparison. Splitting the inner product by the two possible
answers bounds the overlap without dividing by a branch probability.
-/

noncomputable section
namespace Distinctions.Observer.FirstDecision

open Matrix Finset FirstCorner
open scoped ComplexOrder

variable {I : Type} [Fintype I]

def cost (E : Matrix I I ℂ) (x : I → ℂ) : ℝ := (star x ⬝ᵥ (E *ᵥ x)).re

theorem norm_sum (x : I → ℂ) : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  simp only [dotProduct,Pi.star_apply,Complex.re_sum,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem transfer (C : Matrix I I ℂ) (x y : I → ℂ) :
    star x ⬝ᵥ ((Cᴴ*C) *ᵥ y) = star (C *ᵥ x) ⬝ᵥ (C *ᵥ y) := by
  simp only [star_mulVec,dotProduct_mulVec,vecMul_vecMul]

theorem schwarz {E : Matrix I I ℂ} (h : E.PosSemidef) (x y : I → ℂ) :
    ‖star x ⬝ᵥ (E *ᵥ y)‖^2 ≤ cost E x * cost E y := by
  obtain ⟨C,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp h
  simp only [cost,transfer,norm_sum]
  simpa only [dotProduct,Pi.star_apply,norm_star] using
    PartnerChange.cs (star (C *ᵥ x)) (C *ᵥ y)

variable [DecidableEq I]

theorem complement (E : Matrix I I ℂ) (x : I → ℂ) :
    cost (1-E) x + cost E x = (star x ⬝ᵥ x).re := by
  simp [cost,sub_mulVec,dotProduct_sub]

theorem overlap {E : Matrix I I ℂ} {x y : I → ℂ} {e : ℝ}
    (h : E.PosSemidef) (hc : (1-E).PosSemidef)
    (hx : (star x ⬝ᵥ x).re ≤ 1) (hy : (star y ⬝ᵥ y).re ≤ 1)
    (he : cost E x ≤ e) (hf : cost (1-E) y ≤ e) :
    ‖star x ⬝ᵥ y‖ ≤ 2 * Real.sqrt e := by
  have ha : cost E y ≤ 1 := by
    linarith only [complement E y,hy,show 0 ≤ cost (1-E) y from hc.re_dotProduct_nonneg y]
  have hb : cost (1-E) x ≤ 1 := by
    linarith only [complement E x,hx,show 0 ≤ cost E x from h.re_dotProduct_nonneg x]
  have hu : 0 ≤ e := (show 0 ≤ cost E x from h.re_dotProduct_nonneg x).trans he
  have h₀ := Real.le_sqrt_of_sq_le ((schwarz h x y).trans
    ((mul_le_mul he ha (h.re_dotProduct_nonneg _) hu).trans_eq (mul_one _)))
  have h₁ := Real.le_sqrt_of_sq_le ((schwarz hc x y).trans
    ((mul_le_mul hb hf (hc.re_dotProduct_nonneg _) zero_le_one).trans_eq (one_mul _)))
  have hs : star x ⬝ᵥ y = star x ⬝ᵥ (E *ᵥ y) + star x ⬝ᵥ ((1-E) *ᵥ y) := by
    simp [sub_mulVec,dotProduct_sub]
  rw [hs,two_mul]
  exact (norm_add_le _ _).trans (add_le_add h₀ h₁)

variable {K : Type} [Fintype K]

def branch (P : Box) (X : Matrix Word K ℂ) (i : Word × K) : ℂ :=
  (P * X) i.1 i.2

theorem contraction (P Q : Box) (X Y : Matrix Word K ℂ) :
    probe (Y*Xᴴ) P Q = star (branch P X) ⬝ᵥ branch Q Y := by
  have h : probe (Y*Xᴴ) P Q = ((P*X)ᴴ * (Q*Y)).trace := by
    rw [probe,conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm Y]
    simp only [Matrix.mul_assoc]
  rw [h]
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  simp only [trace,diag_apply,mul_apply,conjTranspose_apply,branch,Pi.star_apply]
  rw [Finset.sum_comm]

theorem first_hit [DecidableEq K] {P Q : Box} {X Y : Matrix Word K ℂ} {e : ℝ}
    {E : Matrix (Word × K) (Word × K) ℂ}
    (h : E.PosSemidef) (hc : (1-E).PosSemidef)
    (hx : (star (branch P X) ⬝ᵥ branch P X).re ≤ 1)
    (hy : (star (branch Q Y) ⬝ᵥ branch Q Y).re ≤ 1)
    (he : cost E (branch P X) ≤ e) (hf : cost (1-E) (branch Q Y) ≤ e) :
    ‖probe (Y*Xᴴ) P Q‖ ≤ 2 * Real.sqrt e := by
  rw [contraction]
  exact overlap h hc hx hy he hf

/-- A finite decomposition may use zero weights. Select a positive-weight
component for which all four site and letter costs are small. -/
theorem pure_choice {L : Type} [Fintype L] {ε : ℝ}
    (p : L → ℝ) (err : L → Word → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (he : ∀ i j, 0 ≤ err i j) (hm : ∀ j, ∑ i, p i * err i j ≤ ε) :
    ∃ i, 0 < p i ∧ ∀ j, err i j ≤ 4*ε := by
  have hav : ∑ i, p i * (∑ j, err i j) ≤ 4*ε := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (sum_le_sum (s := univ) (fun j _ => hm j)).trans ?_
    simp [Word]
  have ht : ∃ i, 0 < p i := by
    by_contra! h
    have h0 := Finset.sum_nonpos (s := univ) (fun i _ => h i)
    linarith
  obtain ⟨i,hi⟩ := ht
  by_contra! h
  have bad j (hj : 0 < p j) : p j * (4*ε) < p j * (∑ k, err j k) := by
    obtain ⟨k,hk⟩ := h j hj
    exact mul_lt_mul_of_pos_left (hk.trans_le (single_le_sum (fun u _ => he j u)
      (mem_univ k))) hj
  have hle j (_ : j ∈ univ) : p j * (4*ε) ≤ p j * (∑ k, err j k) := by
    rcases (hp j).eq_or_lt with hj|hj
    · simp [← hj]
    exact (bad j hj).le
  have hlt := sum_lt_sum hle ⟨i,mem_univ i,bad i hi⟩
  rw [← Finset.sum_mul,hs,one_mul] at hlt
  exact (not_lt_of_ge hav) hlt

end Distinctions.Observer.FirstDecision
