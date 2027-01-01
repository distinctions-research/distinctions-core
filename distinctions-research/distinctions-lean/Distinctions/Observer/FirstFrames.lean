module

public import Distinctions.Observer.FirstOverlap
public import Distinctions.Observer.FirstDecisionSite

@[expose] public section

/-!
# Two-dimensional coordinates for a first replacement

An anchor pair consists of two input columns and two ideal output
spinors. The input determinant has modulus at most one. Each measured
column is close to its target, whose phase may be chosen separately.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows

open Matrix FirstCorner FirstDecision Finset

/-- Entrywise perturbation suffices because only a two by two minor
needs to stay invertible. -/
theorem product_gap {x y z w : ℂ} {d : ℝ}
    (h : ‖x-z‖ ≤ 4*d) (k : ‖y-w‖ ≤ 4*d) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖x*y-z*w‖ ≤ 8*d := by
  rw [show x*y-z*w = (x-z)*y+z*(y-w) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  linarith [mul_le_of_le_one_right (norm_nonneg (x-z)) hy,
    mul_le_of_le_one_left (norm_nonneg (y-w)) hz]

def Anchored (R : Mat) (d : ℝ) : Prop :=
  ∃ U Y : Mat, ‖area U‖ ≤ 1 ∧ Small (R*U) ∧ Small Y ∧ 46/100 ≤ ‖area Y‖ ∧
    ∀ i j, ‖(R*U) i j - Y i j‖ ≤ 4*d

theorem Anchored.lower {R : Mat} {d : ℝ} (h : Anchored R d) (hd : d ≤ 1/1000) :
    1/3 ≤ ‖area R‖ := by
  obtain ⟨U,Y,hu,hx,hy,ha,hp⟩ := h
  apply anchors R U _ hu
  have h1 := product_gap (hp false false) (hp true true) (hx true true) (hy false false)
  have h2 := product_gap (hp false true) (hp true false) (hx true false) (hy false true)
  have hg : ‖area (R*U) - area Y‖ ≤ 16*d := by
    unfold area
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith)
  linarith [abs_le.mp ((abs_norm_sub_norm_le (area (R*U)) (area Y)).trans hg)]

variable {K : Type} [Fintype K]

theorem entry {I : Type} [Fintype I] {X : Matrix I Bool ℂ}
    (h : Xᴴ * X = 1) (i : I) (j : Bool) : ‖X i j‖ ≤ 1 := by
  have he := congrArg (fun M : Mat => (M j j).re) h
  simp only [mul_apply,conjTranspose_apply,Complex.star_def,Complex.re_sum,
    ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    Matrix.one_apply_eq,Complex.one_re] at he
  have hs : ‖X i j‖^2 ≤ ∑ k, ‖X k j‖^2 :=
    single_le_sum (f := fun k => ‖X k j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith

abbrev Coeff (K : Type) := Matrix Bool K ℂ

theorem row_mass {X : Coeff K} (h : (X*Xᴴ).trace = 1) (i : Bool) :
    ∑ k, ‖X i k‖^2 ≤ 1 := by
  have hp (z : ℂ) : (z * star z).re = ‖z‖^2 := by
    rw [mul_comm,Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have he := congrArg Complex.re h
  simp only [trace,diag_apply,mul_apply,conjTranspose_apply,hp,Complex.re_sum,
    Complex.one_re] at he
  rw [← he]
  exact single_le_sum (f := fun i => ∑ k, ‖X i k‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)

theorem cross_small {X Y : Coeff K} (hx : (X*Xᴴ).trace = 1) (hy : (Y*Yᴴ).trace = 1) :
    Small (Y*Xᴴ) := by
  intro i j
  have hc := PartnerChange.cs (fun k => Y i k) (fun k => star (X j k))
  simp only [norm_star] at hc
  have h := hc.trans (mul_le_one₀ (row_mass hy i)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (row_mass hx j))
  simp only [mul_apply,conjTranspose_apply]
  nlinarith

end Distinctions.Observer.FirstRows
