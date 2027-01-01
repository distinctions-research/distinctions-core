module

public import Distinctions.Physics.SpeedUnitary

@[expose] public section

/-! # Isolation of a local response

A generator that commutes with the selected test and with the generator
of interest does not affect this test's evolution. Applying this to the
other clusters implements the restriction to local binary measurements
directly on the full density matrix.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped ComplexOrder

variable {ι C : Type} [Fintype ι] [DecidableEq ι]

theorem evolution_add {H G : Op ι} (h : Commute H G) (t : ℝ) :
    evolution (H + G) t = evolution H t * evolution G t := by
  have hs : Commute (t • skew H) (t • skew G) :=
    (((h.smul_left (-Complex.I)).smul_right (-Complex.I)).smul_left t).smul_right t
  simp only [evolution, skew, smul_add]
  exact Matrix.exp_add_of_commute ℝ _ _ hs

theorem idle_test {H A : Op ι} (hh : H.IsHermitian) (h : Commute H A) (t : ℝ) :
    evolveTest H t A = A := by
  have hc : Commute (evolution H t) A := ((h.smul_left (-Complex.I)).smul_left t).exp_left ℝ
  rw [evolveTest, Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc, evolution_unitary hh, one_mul]

theorem other_generator {H G A : Op ι} (hh : H.IsHermitian) (hg : Commute H G)
    (ha : Commute H A) (t : ℝ) : evolveTest (H + G) t A = evolveTest G t A := by
  rw [evolveTest, evolution_add hg, conjTranspose_mul]
  have h := idle_test hh ha t
  unfold evolveTest at h
  calc
    _ = (evolution G t)ᴴ * ((evolution H t)ᴴ * A * evolution H t) * evolution G t := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; rfl

omit [Fintype ι] [DecidableEq ι] in
theorem hermitian_finset_sum {J : Type} (s : Finset J) {G : J → Op ι}
    (h : ∀ j, (G j).IsHermitian) : (∑ j ∈ s, G j).IsHermitian := by
  simp only [IsHermitian, conjTranspose_sum, fun j => (h j).eq]

variable [Fintype C]

/-- A selected readout evolves only under its own cluster. -/
theorem cluster_test {G : C → Op ι} {A : Op ι} {c : C}
    (hG : ∀ l, (G l).IsHermitian)
    (hc : ∀ l, l ≠ c → Commute (G l) (G c))
    (ha : ∀ l, l ≠ c → Commute (G l) A) (t : ℝ) :
    evolveTest (∑ l, G l) t A = evolveTest (G c) t A := by
  classical
  rw [← Finset.sum_erase_add Finset.univ G (Finset.mem_univ c)]
  apply other_generator (hermitian_finset_sum _ hG)
  · exact Commute.sum_left _ _ _ fun l hl => hc l (Finset.mem_erase.mp hl).1
  · exact Commute.sum_left _ _ _ fun l hl => ha l (Finset.mem_erase.mp hl).1

/-- The signed response observable for the same test at two settings. -/
def response (B A : Op ι) (s t : ℝ) : Op ι :=
  (1 / 2 : ℝ) • (evolveTest B s A - evolveTest B t A)

/-- First setting labelled +1, second setting labelled −1, equal priors. -/
def decisionError (ρ σ A : Op ι) : ℝ :=
  ((1 - mean ρ A) + (1 + mean σ A)) / 4

theorem response_formula (ρ B A : Op ι) (s t : ℝ) :
    mean ρ (response B A s t) =
      (mean (evolveState B s ρ) A - mean (evolveState B t ρ) A) / 2 := by
  rw [response, mean_smul, mean_sub, evolveState_mean, evolveState_mean]
  ring

theorem error_formula (ρ B A : Op ι) (s t : ℝ) :
    1 - 2 * decisionError (evolveState B s ρ) (evolveState B t ρ) A =
      mean ρ (response B A s t) := by
  rw [decisionError, response_formula]
  ring

theorem response_range {ρ B A : Op ι} (hr : Density ρ) (hb : B.IsHermitian)
    (ha : Binary A) (s t : ℝ) : |mean ρ (response B A s t)| ∈ Set.Icc (0 : ℝ) 1 := by
  rw [response_formula, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨by positivity, ?_⟩
  have h1 := binary_mean_abs (evolveState_density hb hr s) ha
  have h2 := binary_mean_abs (evolveState_density hb hr t) ha
  linarith [abs_sub (mean (evolveState B s ρ) A) (mean (evolveState B t ρ) A)]

theorem local_speed_limit {ρ A : Op ι} {G : C → Op ι} {c : C} (hr : Density ρ)
    (ha : Binary A) (hG : ∀ l, (G l).IsHermitian)
    (hc : ∀ l, l ≠ c → Commute (G l) (G c))
    (hlocal : ∀ l, l ≠ c → Commute (G l) A) (s t : ℝ) :
    Real.arcsin |mean ρ (response (∑ l, G l) A s t)| ≤ |t - s| * Real.sqrt (variance ρ (G c)) := by
  have h : response (∑ l, G l) A s t = response (G c) A s t := by
    rw [response, cluster_test hG hc hlocal, cluster_test hG hc hlocal, response]
  rw [h, response_formula, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact quantum_speed_limit hr (hG c) ha s t

end Distinctions.Physics
