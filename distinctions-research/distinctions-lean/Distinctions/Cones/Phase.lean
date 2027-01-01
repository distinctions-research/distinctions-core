module

public import Distinctions.Cones.Cut
public import Distinctions.Physics.SpeedHelstrom

@[expose] public section

/-!
# A difference of phase rotations

On the receiver and any auxiliary register, the two conditioned outputs
differ by the one-use coefficient times a difference of unitary conjugates
of the initial state. The binary-test bound therefore requires no estimate
of a trace norm for rectangular off-diagonal blocks.
-/

noncomputable section
namespace Distinctions.Cones.Cut
open Matrix FiniteMatrixQuantum Physics
open scoped Kronecker ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Blocks} {σ : Qubit}

def delta (A : Blocks) (σ : Qubit) := (σ * difference A).trace

def factor (A : Blocks) (σ : Qubit) (s i j : Fin 2) :=
  (σ * ((A s j)ᴴ * A s i)).trace

theorem reverse_factor (A : Blocks) (hs : Density σ) (s i j : Fin 2) :
    factor A σ s i j = star (factor A σ s j i) := by
  rw [factor, factor, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hs.psd.isHermitian.eq, trace_mul_comm]

def φ (z : ℂ) (i : Fin 2) : ℂ := if i = 0 then 1 else z

theorem phase_pair (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ z = (‖z‖ : ℂ) * u := by
  by_cases h : z = 0
  · exact ⟨1,by simp,by simp [h]⟩
  have hz := norm_pos_iff.mpr h
  refine ⟨z / ↑‖z‖, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, div_self hz.ne']
  · field_simp

theorem factor_gap (h : Lift A) (hs : Density σ) {u : ℂ} (hu : ‖u‖ = 1)
    (hz : delta A σ = (‖delta A σ‖:ℂ)*u) (i j : Fin 2) :
    factor A σ 0 i j - factor A σ 1 i j =
      (coefficient A σ:ℂ) * (φ u i * star (φ u j) - φ (-u) i * star (φ (-u) j)) := by
  have e : factor A σ 0 1 0 - factor A σ 1 1 0 = delta A σ := by
    simp only [factor, delta, difference, mul_sub, trace_sub]
  have hc : (coefficient A σ:ℂ) = (‖delta A σ‖:ℂ) / 2 := by simp [coefficient,delta]
  have h1 : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  have hd (s i : Fin 2) : factor A σ s i i = 1 := by
    rw [factor, unit_blocks h, mul_one, hs.normalized]
  rw [hc]
  have bit (k : Fin 2) : k = 0 ∨ k = 1 := by omega
  rcases bit i with rfl | rfl <;> rcases bit j with rfl | rfl
  · simp [φ, hd]
  · rw [reverse_factor A hs 0, reverse_factor A hs 1, ← star_sub, e.trans hz]
    simp [φ]
    ring
  · rw [e.trans hz]
    simp [φ]
    ring
  · simp [φ, hd, h1]

def rotated (ρ : Op (Fin 2 × ι)) (z : ℂ) :=
  let D : Op (Fin 2 × ι) := diagonal fun i => φ z i.1
  D * ρ * Dᴴ

theorem rotated_apply (ρ : Op (Fin 2 × ι)) (z : ℂ) (i j : Fin 2 × ι) :
    rotated ρ z i j = ρ i j * (φ z i.1 * star (φ z j.1)) := by
  simp [rotated, mul_apply, diagonal_apply, apply_ite, ite_mul, mul_ite]
  ring

theorem rotated_density {ρ : Op (Fin 2 × ι)} (hr : Density ρ) {z : ℂ} (hz : ‖z‖ = 1) :
    Density (rotated ρ z) := by
  refine ⟨hr.psd.mul_mul_conjTranspose_same _,?_⟩
  rw [← hr.normalized, trace, trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ‖φ z i.1‖ = 1 := by unfold φ; split <;> simp [hz]
  rw [diag_apply, diag_apply, rotated_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, he, one_pow, Complex.ofReal_one, mul_one]

theorem decomposition (h : Lift A) (hs : Density σ) (ρ : Op (Fin 2 × ι))
    {u : ℂ} (hu : ‖u‖ = 1) (hz : delta A σ = (‖delta A σ‖:ℂ)*u) :
    out A 0 ρ σ - out A 1 ρ σ =
      coefficient A σ • (rotated ρ u - rotated ρ (-u)) := by
  ext i j
  simp only [out, step_apply, sub_apply, smul_apply, rotated_apply, Complex.real_smul]
  rw [← mul_sub]
  change ρ i j * (factor A σ 0 i.1 j.1 - factor A σ 1 i.1 j.1) = _
  rw [factor_gap h hs hu hz]
  ring

theorem single_cut (h : Lift A) (hs : Density σ) {ρ : Op (Fin 2 × ι)} (hr : Density ρ) :
    traceDistance (out_density h 0 hr hs) (out_density h 1 hr hs) ≤ coefficient A σ := by
  obtain ⟨u,hu,hz⟩ := phase_pair (delta A σ)
  obtain ⟨T,ht,he⟩ := trace_test (out_density h 0 hr hs) (out_density h 1 hr hs)
  have hgap := congrArg (fun D => mean D T) (decomposition h hs ρ hu hz)
  simp only [mean, Matrix.sub_mul, trace_sub, Complex.sub_re, smul_mul_assoc,
    trace_smul, Complex.smul_re, smul_eq_mul] at hgap
  have c : 0 ≤ coefficient A σ := by unfold coefficient; positivity
  have hp := binary_mean_abs (rotated_density hr hu) (reflection_binary ht)
  have hn := binary_mean_abs (rotated_density hr (show ‖-u‖ = 1 by simpa using hu)) (reflection_binary ht)
  rw [← he]
  simp only [mean] at hp hn ⊢
  rw [hgap]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hp).2 c,
    mul_le_mul_of_nonneg_left (abs_le.mp hn).1 c]

end Distinctions.Cones.Cut
