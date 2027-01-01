module

public import Distinctions.Cones.Phase
public import Distinctions.Physics.RecoilSpin

@[expose] public section

/-!
# Sharpness of the one-use contraction

The attaining receiver uses a single qubit in the plus state and a
calibrated equatorial measurement. The upper bound allows a correlated
auxiliary of any finite dimension on the receiving side.
-/

noncomputable section
namespace Distinctions.Cones.Cut
open Matrix FiniteMatrixQuantum Physics
open scoped Kronecker ComplexOrder
variable {A : Blocks} {σ : Qubit}

abbrev R := Fin 2 × Unit
def ready : Op R := plusSpin ⊗ₖ (1 : Op Unit)
theorem ready_density : Density ready :=
  density_tensor plus_density ⟨PosSemidef.one, by simp⟩

def test (z : ℂ) : Op R := (!![0, star z; z, 0] : Qubit) ⊗ₖ (1 : Op Unit)

private theorem cancel_phase {u : ℂ} (hu : ‖u‖ = 1) : u * star u = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]

theorem test_binary {u : ℂ} (hu : ‖u‖ = 1) : Binary (test u) := by
  unfold test
  apply binary_left
  apply reflection_binary
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have h := cancel_phase hu
    rw [Complex.star_def] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mul_apply, Fin.sum_univ_two, one_apply, mul_comm (starRingEnd ℂ u) u,h]

private theorem ready_mean (u v : ℂ) :
    mean (rotated ready v) (test u) = (v * star u / 2 + star v * u / 2).re := by
  unfold mean
  congr 1
  simp [trace, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, rotated_apply,
    test, ready, plusSpin, φ]
  ring

theorem single_attained (h : Lift A) (hs : Density σ) :
    traceDistance (out_density h 0 ready_density hs) (out_density h 1 ready_density hs) =
      coefficient A σ := by
  obtain ⟨u,hu,hz⟩ := phase_pair (delta A σ)
  refine le_antisymm (single_cut h hs ready_density) ?_
  have hgap := congrArg (fun D => mean D (test u)) (decomposition h hs ready hu hz)
  have hc : mean (rotated ready u) (test u) = 1 := by
    rw [ready_mean u, mul_comm (star u) u, cancel_phase hu]
    norm_num
  have hd : mean (rotated ready (-u)) (test u) = -1 := by
    rw [ready_mean u, star_neg, neg_mul, neg_mul, mul_comm (star u) u, cancel_phase hu]
    norm_num
  refine le_trans ?_ (trace_bound (out_density h 0 ready_density hs)
    (out_density h 1 ready_density hs) (test_binary hu))
  simp only [mean, Matrix.sub_mul, trace_sub, Complex.sub_re, smul_mul_assoc,
    trace_smul, Complex.smul_re, smul_eq_mul] at hgap hc hd ⊢
  rw [hgap,hc,hd]
  linarith

end Distinctions.Cones.Cut
