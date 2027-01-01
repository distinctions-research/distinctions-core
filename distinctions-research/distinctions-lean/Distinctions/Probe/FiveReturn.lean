module

public import Distinctions.Probe.Five
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A fixed reversible step with arbitrarily dark even powers

The orbit of the rotation is compact. Consecutive terms of a convergent
subsequence of its even powers give differences approaching the identity.
The angle π√2 avoids the dark points at every nonzero integer power.
-/

noncomputable section
namespace Distinctions.Probe.Five
open Real Filter Topology Set

def Aperiodic (θ : ℝ) := ∀ n : ℤ, n ≠ 0 → sin (n * θ) ≠ 0

theorem Aperiodic.separated {θ : ℝ} (h : Aperiodic θ) (i j : Index) (hij : i ≠ j) :
    sin (i.val * θ - j.val * θ) ≠ 0 := by
  have hn : (i.val : ℤ) - j.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show i.val ≠ j.val from fun he => hij (Fin.ext he)))
  simpa [sub_mul] using h _ hn

private theorem descent (m n : ℕ) (h : n^2 = 2 * m^2) : m = 0 := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    by_contra hm
    obtain ⟨k, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ n^2 from ⟨_, h⟩)
    have hk : m^2 = 2 * k^2 := by nlinarith only [h]
    obtain ⟨l, hl⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ m^2 from ⟨_, hk⟩)
    have hkl : k^2 = 2 * l^2 := by rw [hl] at hk; nlinarith only [hk]
    have hz := ih l (by omega) k hkl
    omega

theorem sqrt_two_step : Aperiodic (Real.sqrt 2 * π) := by
  intro m hm hs
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
  rw [← mul_assoc] at hn
  have he := mul_right_cancel₀ Real.pi_pos.ne' hn
  have h : (n : ℝ)^2 = 2 * (m : ℝ)^2 := by
    rw [he, mul_pow, Real.sq_sqrt (by norm_num), mul_comm]
  have hi : n^2 = 2 * m^2 := by exact_mod_cast h
  have hn' := congrArg Int.natAbs hi
  simp only [Int.natAbs_pow, Int.natAbs_mul] at hn'
  exact hm (Int.natAbs_eq_zero.mp (descent _ _ hn'))

/-- The reference rate is strictly positive at each selected even power.
Both coordinates of the rotations converge, so calibrated limits can be
taken directly along these integer powers. -/
theorem Aperiodic.returns {θ : ℝ} (h : Aperiodic θ) :
    ∃ k : ℕ → ℤ, (∀ n, 0 < k n) ∧
      (∀ n, 0 < sin (((2*k n : ℤ) : ℝ) * θ)^4) ∧
      Tendsto (fun n => cos (((2*k n : ℤ) : ℝ) * θ)) atTop (𝓝 1) ∧
      Tendsto (fun n => sin (((2*k n : ℤ) : ℝ) * θ)) atTop (𝓝 0) := by
  let angle := fun n : ℕ => 2 * (n : ℝ) * θ
  let z := fun n => (cos (angle n), sin (angle n))
  have hz (n) : z n ∈ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 :=
    ⟨abs_le.mp (Real.abs_cos_le_one _), abs_le.mp (Real.abs_sin_le_one _)⟩
  obtain ⟨p, _, f, hf, ht⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hz
  let k (n : ℕ) := (f (n+1) : ℤ) - f n
  have hk (n) : 0 < k n := sub_pos.mpr (by exact_mod_cast hf (Nat.lt_succ_self n))
  have he (n) : ((2*k n : ℤ) : ℝ) * θ = angle (f (n+1)) - angle (f n) := by
    simp [k,angle]
    ring
  have hc : Tendsto (fun n => cos (angle (f n))) atTop (𝓝 p.1) := ht.fst_nhds
  have hs : Tendsto (fun n => sin (angle (f n))) atTop (𝓝 p.2) := ht.snd_nhds
  have hp : p.1*p.1 + p.2*p.2 = 1 := by
    apply tendsto_nhds_unique ((hc.mul hc).add (hs.mul hs))
    simp only [← pow_two, Real.cos_sq_add_sin_sq]
    exact tendsto_const_nhds
  have hc' := hc.comp (tendsto_add_atTop_nat 1)
  have hs' := hs.comp (tendsto_add_atTop_nat 1)
  refine ⟨k,hk,fun n => by
    have hne := h (2*k n) (ne_of_gt (mul_pos (by decide) (hk n)))
    exact pow_pos (sq_pos_of_ne_zero hne) 2 |>.trans_eq (by ring), ?_, ?_⟩
  · simp only [he, Real.cos_sub]
    simpa only [hp,Function.comp_def] using (hc'.mul hc).add (hs'.mul hs)
  · simp only [he, Real.sin_sub]
    simpa only [mul_comm p.2 p.1, sub_self,Function.comp_def] using (hs'.mul hc).sub (hc'.mul hs)

end Distinctions.Probe.Five
