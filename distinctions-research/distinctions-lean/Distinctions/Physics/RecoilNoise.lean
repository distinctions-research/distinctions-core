module

public import Distinctions.Physics.RecoilTrace

@[expose] public section

/-!
# The depth certificate survives readout errors

A total equal-prior error of at most 1/100 across 100 readers suffices
at the same variance budget as for perfect records. The proof only needs
the sum of the errors, so their distribution among readers is arbitrary.
-/

noncomputable section
namespace Distinctions.Physics
open Matrix FiniteMatrixQuantum Real
open scoped ComplexOrder Kronecker

private theorem angle_lower : 9 * π / 19 ≤ arcsin (997 / 1000) := by
  have hp := Real.pi_pos
  have h3 : 3 ≤ π := by
    by_contra! h
    have h1 := le_of_abs_le (sin_bound (x := π/6) (by rw [abs_of_pos (by positivity)]; linarith))
    rw [sin_pi_div_six, abs_of_pos (by positivity)] at h1
    have h2 : 0 ≤ (π/6)^3 * (1/6 - π/6 * (5/96)) :=
      mul_nonneg (by positivity) (by linarith)
    linarith only [h1,h2,h]
  have hb := le_of_abs_le (cos_bound (x := 3/38) (by rw [abs_of_pos (by positivity)]; norm_num))
  rw [abs_of_pos (by positivity)] at hb
  norm_num at hb
  have hc : cos (π/38) ≤ cos (3/38) :=
    cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
  have hs : sin (9 * π / 19) ≤ 997 / 1000 := by
    rw [show 9 * π / 19 = π / 2 - π / 38 by ring, sin_pi_div_two_sub]
    linarith
  exact (arcsin_sin (x := 9 * π / 19) (by linarith) (by linarith)).symm.trans_le
    (arcsin_le_arcsin hs)

namespace ProbeSystem

variable {ι κ Ω C J : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
  [Fintype C] [DecidableEq C] [Nonempty C] [Fintype J] [Fintype κ] [DecidableEq κ]
  {τ P : Op κ} {hbar d : ℝ} {k : ℕ} (p : ProbeSystem ι Ω C J k)

/-- Restrict the observed readers without changing the generator, states or
component-dependent cluster partitions. -/
def restrictReaders (S : Finset J) : ProbeSystem ι Ω C S k where
  reader j := p.reader j.val
  cluster := p.cluster
  g i j := p.g i j.val
  G := p.G
  B := p.B
  state := p.state
  w := p.w
  weights := p.weights
  normalized := p.normalized
  depth i c := by
    refine le_trans (Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
      (p.depth i c)
    exact fun j h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
  total := p.total
  product := p.product
  support := p.support
  disjoint := p.disjoint
  localize i j := p.localize i j.val

/-- Apply the integer refinement to any subset, ignoring all other errors. -/
theorem subset_packed_recoil (hτ : Density τ) (hp : P.IsHermitian)
    (hh : 0 < hbar) (hd : 0 < d) (s : ℝ) (S : Finset J) {n : ℕ} {q : ℝ}
    (hn : 0 < n) (hcard : (n - 1) * k < S.card) (hq : 0 ≤ q)
    (hbudget : ∑ j ∈ S, (1 - p.distinguishability s (s + d / hbar) j) ≤ n * (1 - q)) :
    hbar ^ 2 / d ^ 2 * n * arcsin q ^ 2 ≤
      variance (τ ⊗ₖ p.initial) (P ⊗ₖ (1 : Op ι) - (1 : Op κ) ⊗ₖ p.B) - variance τ P := by
  have hc : (n - 1) * k < Fintype.card S := by rwa [Fintype.card_coe]
  rw [← Finset.sum_attach] at hbudget
  exact (p.restrictReaders S).trace_packed_recoil hτ hp hh hd s hn hc hq hbudget

/-- A total error of 1/100 on 97 or more readers is sufficient.
In particular, among 100 readers, up to three can be discarded entirely. -/
theorem depth_from_subset (hτ : Density τ) (hp : P.IsHermitian)
    (hh : 0 < hbar) (hd : 0 < d) (s : ℝ) (S : Finset J) (hcount : 97 ≤ S.card)
    (herr : ∑ j ∈ S, (1 - p.distinguishability s (s + d / hbar) j) / 2 ≤ 1 / 100)
    (hbudget : variance (τ ⊗ₖ p.initial) (P ⊗ₖ (1 : Op ι) - (1 : Op κ) ⊗ₖ p.B)
      - variance τ P ≤ hbar ^ 2 / d ^ 2 * (25 * π ^ 2 / 16)) :
    17 ≤ k := by
  by_contra! hk
  have hcard : (7 - 1) * k < S.card := by omega
  rw [← Finset.sum_div] at herr
  have h := (p.subset_packed_recoil hτ hp hh hd s S (q := 997/1000) (by decide : 0 < 7)
    hcard (by norm_num) (by norm_num only [Nat.cast_ofNat]; linarith only [herr])).trans hbudget
  rw [mul_assoc] at h
  have h' := le_of_mul_le_mul_left h (show 0 < hbar ^ 2 / d ^ 2 by positivity)
  have ht := pow_le_pow_left₀ (by positivity) angle_lower 2
  norm_num at h'
  linarith only [h', ht, Real.pi_pos, show 0 < π^2 by positivity]

/-- Average optimal error at most 0.0001 across 100 readers. -/
theorem noisy_hundred_depth (hτ : Density τ) (hp : P.IsHermitian)
    (hh : 0 < hbar) (hd : 0 < d) (s : ℝ) (hcount : Fintype.card J = 100)
    (herr : ∑ j, (1 - p.distinguishability s (s + d / hbar) j) / 2 ≤ 1 / 100)
    (hbudget : variance (τ ⊗ₖ p.initial) (P ⊗ₖ (1 : Op ι) - (1 : Op κ) ⊗ₖ p.B)
      - variance τ P ≤ hbar ^ 2 / d ^ 2 * (25 * π ^ 2 / 16)) :
    17 ≤ k := by
  exact p.depth_from_subset hτ hp hh hd s Finset.univ (by simp [hcount]) herr hbudget

end ProbeSystem
end Distinctions.Physics
