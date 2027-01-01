module

public import Distinctions.Physics.BranchTests

@[expose] public section

/-!
# The product threshold for arbitrary pure branch vectors

The scalar overlap uses the complex modulus. The phases can be absorbed
into a source test. Zero overlap and identical branches are included.
-/

noncomputable section
namespace Distinctions.Physics.Branches
open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder
variable {ι μ : Type} [Fintype ι] [Fintype μ] {F : Vectors ι} {E : Vectors μ}

def overlap (F : Vectors ι) := ‖(Fᴴ * F) 0 1‖

def bias (F : Vectors ι) := Real.sqrt (1 - overlap F ^ 2)

def frame (u v : ℝ) : Qubit := !![↑u, ↑u; ↑v, -↑v]

def symmetric (b : ℝ) : Qubit := !![1, ↑b; ↑b, 1]

theorem overlap_sq (h : UnitCols F) : overlap F ^ 2 ≤ 1 := by
  let G := Fᴴ * F
  let z := G 0 1
  have hh := posSemidef_conjTranspose_mul_self F
  have he : G 1 0 = star z := (hh.isHermitian.apply 1 0).symm
  have hp := hh.re_dotProduct_nonneg ![-z,1]
  change 0 ≤ (star ![-z,(1:ℂ)] ⬝ᵥ G *ᵥ ![-z,(1:ℂ)]).re at hp
  have hz : G 0 1 = z := rfl
  have hd : ∀ i, G i i = 1 := h
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, hd, hz, he, one_mul, mul_one, neg_add_cancel, mul_zero, zero_add,
    star_one, mul_neg, mul_comm (star z) z, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.one_re] at hp
  simp [mul_comm (starRingEnd ℂ z) z, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hp
  change ‖z‖ ^ 2 ≤ 1
  rwa [← Complex.ofReal_pow, Complex.ofReal_re] at hp

theorem bias_relation (h : UnitCols F) : overlap F ^ 2 + bias F ^ 2 = 1 := by
  rw [bias, Real.sq_sqrt (sub_nonneg.mpr (overlap_sq h))]
  ring

private theorem factor_phase (z : ℂ) : ∃ d : ℂ, ‖d‖ = 1 ∧ z = (‖z‖:ℂ) * d := by
  by_cases h : z = 0
  · exact ⟨1,by simp,by simp [h]⟩
  have hz := norm_pos_iff.mpr h
  refine ⟨z / ↑‖z‖, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, div_self hz.ne']
  · field_simp

theorem gram_gauge (h : UnitCols F) :
    ∃ d : Fin 2 → ℂ, (∀ i, ‖d i‖ = 1) ∧ Fᴴ * F = gauge d (symmetric (overlap F)) := by
  obtain ⟨z,hz,he⟩ := factor_phase ((Fᴴ * F) 0 1)
  change (Fᴴ * F) 0 1 = (overlap F:ℂ) * z at he
  have hh := (posSemidef_conjTranspose_mul_self F).isHermitian.apply 1 0
  rw [he] at hh
  refine ⟨![1,z],by intro i; fin_cases i <;> simp [hz],?_⟩
  ext i j
  rw [gauge_apply]
  fin_cases i <;> fin_cases j
  · simpa [symmetric] using h 0
  · simpa [symmetric] using he
  · simpa [symmetric,mul_comm] using hh.symm
  · simpa [symmetric, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hz] using h 1

theorem canonical (h : UnitCols F) :
    ∃ (u v : ℝ) (d : Fin 2 → ℂ), u^2+v^2 = 1 ∧ bias F = 2*u*v ∧
      (∀ i, ‖d i‖ = 1) ∧ Fᴴ * F = gauge d ((frame u v)ᴴ * frame u v) := by
  obtain ⟨d,hd,he⟩ := gram_gauge h
  let r := overlap F
  have hr : 0 ≤ r := norm_nonneg _
  have hr' : r ≤ 1 := by nlinarith [show r ^ 2 ≤ 1 from overlap_sq h]
  let u := Real.sqrt ((1+r)/2)
  let v := Real.sqrt ((1-r)/2)
  have hu : u^2 = (1+r)/2 := Real.sq_sqrt (by linarith)
  have hv : v^2 = (1-r)/2 := Real.sq_sqrt (by linarith)
  refine ⟨u,v,d,by linarith,?_,hd,?_⟩
  · have hsq : (2*u*v)^2 = 1-r^2 := by rw [mul_pow, mul_pow, hu, hv]; ring
    exact (congrArg Real.sqrt hsq.symm).trans (Real.sqrt_sq (by unfold u v; positivity))
  · have hm : (frame u v)ᴴ * frame u v = symmetric r := by
      have hu' : (u:ℂ)^2 = (1+(r:ℂ))/2 := by exact_mod_cast hu
      have hv' : (v:ℂ)^2 = (1-(r:ℂ))/2 := by exact_mod_cast hv
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [frame,symmetric,mul_apply,Fin.sum_univ_two, ← pow_two,hu',hv'] <;> ring
    rw [hm]
    exact he

theorem canonical_reduced (u v b : ℝ) :
    reduced (frame u v) (symmetric b) = productState u v b := by
  have hf (i : Pair) : frame u v i.2 i.1 = ↑(branch u v i) := by
    rcases i with ⟨s,f⟩
    fin_cases s <;> fin_cases f <;> simp [frame, branch]
  have hg (i j : Fin 2) : symmetric b j i = ↑(if i = j then 1 else b : ℝ) := by
    fin_cases i <;> fin_cases j <;> simp [symmetric]
  ext i j
  rw [reduced_apply, hf, hf, hg]
  simp only [productState, of_apply, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

theorem threshold [DecidableEq ι] (hf : UnitCols F) (he : UnitCols E) :
    IsGreatest (scores (partialTrace (joint F E)))
      (2 * max 1 (Real.sqrt (1 + bias F ^ 2 - bias E ^ 2))) := by
  obtain ⟨u,v,d,h,hb,hd,hg⟩ := canonical hf
  obtain ⟨e,he',heq⟩ := gram_gauge he
  rw [discard, heq, scores_eq hg hd he', canonical_reduced]
  exact product_threshold h (bias_relation he) hb

end Distinctions.Physics.Branches
