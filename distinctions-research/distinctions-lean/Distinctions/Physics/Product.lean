module

public import Distinctions.Physics.Optimization

@[expose] public section

/-! # Product-branch record threshold, The Physics of a Record, §14

Work on the compressed supports of the two fragment branches. Their
coordinates are (u,v) and (u,-v). The external branches have coordinates
(1,0) and (b,e). The distinguishabilities are d = 2uv and e.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

def branch (u v : ℝ) (i : Pair) : ℝ :=
  if i.2 = 0 then u else if i.1 = 0 then v else -v

/-- The two-qubit reduced state after tracing out the external branches. -/
def productState (u v b : ℝ) : Op Pair := of fun i j =>
  ↑(branch u v i * branch u v j * (if i.1 = j.1 then 1 else b) / 2 : ℝ)

/-- Explicit Gram factor from the source, fragment and external amplitudes. -/
def productFactor (u v b e : ℝ) : Matrix Pair Pair ℂ := of fun k i =>
  ↑(branch u v i * (if i.1 = 0 then (if k.1 = 0 then 1 else 0)
                      else if k.1 = 0 then b else e) / 2 : ℝ)

theorem product_density {u v b e : ℝ} (h : u ^ 2 + v ^ 2 = 1) (he : b ^ 2 + e ^ 2 = 1) :
    Density (productState u v b) := by
  constructor
  · let V := productFactor u v b e
    have hf : productState u v b = Vᴴ * V := by
      have hc : (b : ℂ) ^ 2 + (e : ℂ) ^ 2 = 1 := by exact_mod_cast he
      ext i j
      rcases i with ⟨i, s⟩
      rcases j with ⟨j, t⟩
      fin_cases i <;> fin_cases j <;>
        simp [productState, V, productFactor, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination -(↑(branch u v (1, s)) * ↑(branch u v (1, t)) / 2 : ℂ) * hc
    rw [hf]
    exact posSemidef_conjTranspose_mul_self _
  · have hc : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 = 1 := by exact_mod_cast h
    simp [trace, productState, branch, Fintype.sum_prod_type, Fin.sum_univ_two]
    linear_combination hc

set_option maxHeartbeats 1200000 in
theorem product_table {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) (b : ℝ) :
    Table (productState u v b) b (2 * u * v) (b * (2 * u * v)) := by
  intro p q
  simp [mean, trace, productState, branch, Fintype.sum_prod_type, Fin.sum_univ_two, mul_apply,
    spin, V3.corr, Complex.div_ofNat_re, Complex.div_ofNat_im]
  linear_combination b * p.x * q.z * h

/-- The optimum of the absolute Bell score over binary local measurements. -/
def ScoreSet (ρ : Op Pair) : Set ℝ :=
  {s | ∃ A A' B B' : Qubit, Binary A ∧ Binary A' ∧ Binary B ∧ Binary B' ∧
    |mean ρ (bell A A' B B')| = s}

theorem table_exact {ρ : Op Pair} {a b c : ℝ} (hd : Density ρ) (ht : Table ρ a b c)
    (hca : c ^ 2 ≤ a ^ 2) (hcb : c ^ 2 ≤ b ^ 2) :
    IsGreatest (ScoreSet ρ) (optimum a b) := by
  constructor
  · obtain ⟨A, A', B, B', ha, ha', hb, hb', he⟩ := table_attained hd ht
    refine ⟨A, A', B, B', ha, ha', hb, hb', ?_⟩
    rw [he, abs_of_nonneg]
    unfold optimum
    positivity
  · rintro _ ⟨A, A', B, B', ha, ha', hb, hb', rfl⟩
    exact table_upper hd ht hca hcb ha ha' hb hb'

/-- Theorem 5 in compressed branch coordinates. This quantifies over all
binary contractions, allowing constant settings and rank-deficient supports. -/
theorem product_threshold {u v b e d : ℝ} (h : u ^ 2 + v ^ 2 = 1) (he : b ^ 2 + e ^ 2 = 1)
    (hd : d = 2 * u * v) :
    IsGreatest (ScoreSet (productState u v b)) (2 * max 1 (Real.sqrt (1 + d ^ 2 - e ^ 2))) := by
  have hd2 : d ^ 2 ≤ 1 := by
    rw [hd]
    nlinarith [sq_nonneg (u ^ 2 - v ^ 2), congrArg (fun x : ℝ => x ^ 2) h]
  have hb : b ^ 2 ≤ 1 := by nlinarith
  have ht := product_table h b
  rw [← hd] at ht
  rw [show 1 + d ^ 2 - e ^ 2 = b ^ 2 + d ^ 2 by linarith]
  apply table_exact (product_density h he) ht
  · rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hd2
  · rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hb

/-- Strict violation is equivalent to greater distinguishability on F. -/
theorem product_violation_iff {u v b e d : ℝ} (h : u ^ 2 + v ^ 2 = 1)
    (he : b ^ 2 + e ^ 2 = 1) (hd : d = 2 * u * v) (hd0 : 0 ≤ d) (he0 : 0 ≤ e) :
    (∃ s ∈ ScoreSet (productState u v b), 2 < s) ↔ e < d := by
  have hs := product_threshold h he hd
  have hsqrt : Real.sqrt (1 + d ^ 2 - e ^ 2) ≤ 1 ↔ d ≤ e := by
    rw [Real.sqrt_le_iff]
    have hsq := (sq_le_sq (a := d) (b := e))
    rw [abs_of_nonneg hd0, abs_of_nonneg he0] at hsq
    rw [← hsq]
    constructor
    · intro h'
      linarith
    · intro h'
      constructor <;> linarith
  constructor
  · rintro ⟨s, hm, hg⟩
    by_contra! hn
    have hb := hs.2 hm
    rw [max_eq_left (hsqrt.mpr hn)] at hb
    linarith
  · intro hgt
    have hr : 1 < Real.sqrt (1 + d ^ 2 - e ^ 2) := lt_of_not_ge (mt hsqrt.mp (not_le.mpr hgt))
    refine ⟨_, hs.1, ?_⟩
    rw [max_eq_right hr.le]
    linarith

end Distinctions.Physics
