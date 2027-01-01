module

public import Distinctions.Observer.FirstCornerIsometry

@[expose] public section

/-!
# From four site error budgets to aligned logical words

The controls are an effect on the damaged word and private material,
and two orthogonal write isometries on the same at-most-two-dimensional
space. A normalized coefficient matrix may entangle this space with
arbitrary finite scratch storage. Each error bound sums both branches
at a site, including zero-probability branches.
-/

noncomputable section
namespace Distinctions.Observer.FirstDecision

open Matrix Finset FirstCorner FiniteMatrixQuantum
open scoped ComplexOrder

def reset (s i : Bool) : Box := if s then B i else A i

variable {K : Type} [Fintype K]

def loss (E : Op (Word × K)) (X : Matrix Word K ℂ) (s : Bool) : ℝ :=
  ∑ i, cost E (branch (reset s i) X)

theorem branch_sum (X : Matrix Word K ℂ) (s : Bool) :
    ∑ i, (star (branch (reset s i) X) ⬝ᵥ branch (reset s i) X) = (X*Xᴴ).trace := by
  simp only [← contraction,Fintype.sum_bool]
  cases s <;> simp only [reset,Bool.false_eq_true,if_false,if_true,aa,bb,trace,
    Fintype.sum_prod_type,Fintype.sum_bool,diag_apply] <;> ring

theorem branch_unit {X : Matrix Word K ℂ} (hx : (X*Xᴴ).trace = 1) (s i : Bool) :
    (star (branch (reset s i) X) ⬝ᵥ branch (reset s i) X).re ≤ 1 := by
  have h := congrArg Complex.re (branch_sum X s)
  rw [hx,Complex.re_sum,Complex.one_re] at h
  rw [← h]
  apply single_le_sum _ (mem_univ i)
  intro j _
  rw [norm_sum]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem branch_loss {E : Op (Word × K)} (h : E.PosSemidef) (X : Matrix Word K ℂ)
    (s i : Bool) : cost E (branch (reset s i) X) ≤ loss E X s :=
  single_le_sum (f := fun j => cost E (branch (reset s j) X))
    (fun _ _ => h.re_dotProduct_nonneg _) (mem_univ i)

variable [DecidableEq K]

theorem all_products {X Y : Matrix Word K ℂ} {e : ℝ} {E : Op (Word × K)}
    (h : E.PosSemidef) (hc : (1-E).PosSemidef)
    (hx : (X*Xᴴ).trace = 1) (hy : (Y*Yᴴ).trace = 1)
    (he : ∀ s, loss E X s ≤ e) (hf : ∀ s, loss (1-E) Y s ≤ e) :
    Probes (Y*Xᴴ) (2*Real.sqrt e) := by
  intro i j
  have ht (s t : Bool) := first_hit h hc (branch_unit hx s i) (branch_unit hy t j)
    ((branch_loss h X s i).trans (he s)) ((branch_loss hc Y t j).trans (hf t))
  exact ⟨ht false false,ht true true,ht false true,ht true false⟩

variable {L : Type} [Fintype L] [DecidableEq L]

omit [DecidableEq K] in
theorem normalize {U : Matrix Word L ℂ} {W : Matrix L K ℂ}
    (hu : Uᴴ * U = 1) (hw : (W*Wᴴ).trace = 1) :
    ((U*W)*(U*W)ᴴ).trace = 1 := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U W,trace_mul_cycle,
    hu,Matrix.one_mul,hw]

/-- The coordinates on the two physical sites are fixed for this
history so that both replacement words use the local zero direction. -/
theorem site_alignment [Nonempty L] {W : Matrix L K ℂ} {U V : Matrix Word L ℂ}
    {E : Op (Word × K)} {d e : ℝ}
    (hu : Uᴴ*U = 1) (hv : Vᴴ*V = 1) (ho : Vᴴ*U = 0)
    (hw : (W*Wᴴ).trace = 1) (hl : Fintype.card L ≤ 2)
    (h : E.PosSemidef) (hc : (1-E).PosSemidef)
    (he : ∀ s, loss E (V*W) s ≤ e) (hf : ∀ s, loss (1-E) (U*W) s ≤ e)
    (hd : 0 ≤ d) (hd' : d^2 = 224*e) :
    ∃ (s : ℝ) (u : L → ℂ), 1/2 ≤ s ∧ star u ⬝ᵥ u = 1 ∧
      (W*Wᴴ) *ᵥ u = (s : ℂ) • u ∧
      ∃ a b, Opposite a b ∧ Near d (U *ᵥ u) a ∧ Near d (V *ᵥ u) b := by
  have hg : Density (W*Wᴴ) := ⟨posSemidef_self_mul_conjTranspose _,hw⟩
  apply aligned hu hv ho hg hl (by nlinarith [sq_nonneg d]) hd hd'
  have hh := all_products h hc (normalize hv hw) (normalize hu hw) he hf
  simpa only [conjTranspose_mul,Matrix.mul_assoc] using hh

end Distinctions.Observer.FirstDecision
