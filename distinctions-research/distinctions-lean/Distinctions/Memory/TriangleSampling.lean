module

public import Distinctions.Memory.TriangleSpectral
public import Distinctions.Probe.FiveReturn

@[expose] public section

/-!
# What a Memory Must Do §35 – implementing the spectral test

An irrational step suffices even with the extra constraint that all
five repetition counts lie in one arithmetic progression. We work with
lifts modulo 2π so that taking an inverse shift preserves the sine itself.
-/

noncomputable section
namespace Distinctions.Memory.Spectral
open Real Distinctions.Probe.Five

/-- Aperiodicity is the irrationality criterion used for the probe.
A cyclic subgroup containing θ and 2π would give a nonzero dark power. -/
theorem dense_phases {θ : ℝ} (h : Aperiodic θ) :
    Dense (AddSubgroup.closure {θ, 2*π} : Set ℝ) := by
  rcases AddSubgroup.dense_or_cyclic (AddSubgroup.closure {θ, 2*π}) with hd | ⟨c, hc⟩
  · exact hd
  rw [← AddSubgroup.zmultiples_eq_closure] at hc
  have hs : ({θ, 2*π} : Set ℝ) ⊆ AddSubgroup.zmultiples c :=
    hc ▸ AddSubgroup.subset_closure
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hs (by simp : θ ∈ ({θ, 2*π} : Set ℝ)))
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hs (by simp : 2*π ∈ ({θ, 2*π} : Set ℝ)))
  rw [zsmul_eq_mul] at hm hn
  have hne : n ≠ 0 := by
    rintro rfl
    simp [Real.pi_ne_zero] at hn
  exfalso
  apply h n hne
  rw [← hm, mul_left_comm, hn]
  simpa using Real.sin_add_int_mul_two_pi 0 m

/-- Every target admits an integer repetition, up to a whole turn. -/
theorem approximate_phase {θ : ℝ} (h : Aperiodic θ) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n k : ℤ, |x - (n * θ + k * (2*π))| < δ := by
  obtain ⟨y, hy, hy'⟩ := Metric.dense_iff.mp (dense_phases h) x δ hδ
  obtain ⟨n,k,rfl⟩ := AddSubgroup.mem_closure_pair.mp hy'
  refine ⟨n,k,?_⟩
  rw [Metric.mem_ball,dist_comm,Real.dist_eq] at hy
  simpa only [zsmul_eq_mul] using hy

/-- A single stride realizes all five targets simultaneously. -/
theorem five_phases {θ : ℝ} (h : Aperiodic θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n k : ℤ, ∀ i : Five, |(i.val : ℝ)*π/5 - i.val * (n * θ + k * (2*π))| ≤ δ := by
  obtain ⟨n,k,hk⟩ := approximate_phase h (π/5) (show 0 < δ/4 by positivity)
  refine ⟨n,k,fun i => ?_⟩
  rw [mul_div_assoc, ← mul_sub,abs_mul,Nat.abs_cast]
  have hi : (i.val : ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
  exact (mul_le_mul hi hk.le (abs_nonneg _) (by norm_num)).trans (by linarith)

/-- Use counts 0, n, 2n, 3n, 4n and the corresponding exact inverse shifts. -/
def repetitions (θ : ℝ) (n : ℤ) : Test := Matrix.of fun i j =>
  sin ((((j.val : ℤ) * n - i.val * n : ℤ) : ℝ) * θ)^4

theorem sampled_test {θ : ℝ} (h : Aperiodic θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℤ, ∀ (A : Test) (ε : ℝ), (∀ i j, |repetitions θ n i j - A i j| ≤ ε) →
      ∀ i j, |M i j - A i j| ≤ 8 * δ + ε := by
  obtain ⟨n,k,hn⟩ := five_phases h hδ
  refine ⟨n,fun A ε hA => perturbed hn (fun i j => ?_)⟩
  rw [show (j.val : ℝ) * (n * θ + k * (2*π)) - i.val * (n * θ + k * (2*π)) =
    ((((j.val : ℤ) * n - i.val * n : ℤ) : ℝ) * θ) +
      (((j.val : ℤ) * k - i.val * k : ℤ) : ℝ) * (2*π) by push_cast; ring,
    Real.sin_add_int_mul_two_pi]
  exact hA i j

private theorem abs_stride (θ : ℝ) (n : ℤ) :
    repetitions θ |n| = repetitions θ n := by
  rcases le_total 0 n with hn | hn
  · rw [abs_of_nonneg hn]
  rw [abs_of_nonpos hn]
  ext i j
  simp only [repetitions,Matrix.of_apply]
  rw [show (((j.val : ℤ) * -n - i.val * -n : ℤ) : ℝ) * θ =
    - ((((j.val : ℤ) * n - i.val * n : ℤ) : ℝ) * θ) by push_cast; ring, Real.sin_neg]
  ring

/-- For a prescribed positive phase tolerance, one fixed, positive stride
works for every proposed fit and every simultaneous sampling error.
The exact data have full rank. -/
theorem sampling_obstruction {θ : ℝ} (h : Aperiodic θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℤ, 0 < n ∧ (repetitions θ n).rank = 5 ∧
      ∀ (A : Test) (ε : ℝ), (∀ i j, |repetitions θ n i j - A i j| ≤ ε) →
        (A.rank ≤ 3 → √2 / 16 ≤ 8 * δ + ε) ∧
        (A.rank ≤ 4 → 1 / 16 ≤ 8 * δ + ε) := by
  have hd : 0 < min δ (1/256) := lt_min hδ (by norm_num)
  obtain ⟨n,hn⟩ := sampled_test h hd
  have hr : (repetitions θ n).rank = 5 := by
    have hu : (repetitions θ n).rank ≤ 5 := Matrix.rank_le_card_width _
    by_contra he
    have h₄ : (repetitions θ n).rank ≤ 4 := by omega
    have hlo := rank_four h₄ (hn _ 0 (fun _ _ => by simp))
    linarith only [hlo,min_le_right δ (1/256)]
  have hne : n ≠ 0 := by
    rintro rfl
    have hz : repetitions θ 0 = 0 := by ext; simp [repetitions]
    rw [hz,Matrix.rank_zero] at hr
    contradiction
  refine ⟨|n|,abs_pos.mpr hne,?_,?_⟩
  · rwa [abs_stride]
  intro A ε hA
  rw [abs_stride] at hA
  have he (i j : Five) : |M i j - A i j| ≤ 8 * δ + ε :=
    (hn A ε hA i j).trans (by linarith only [min_le_left δ (1/256)])
  exact ⟨fun h₃ => rank_three h₃ he,fun h₄ => rank_four h₄ he⟩

end Distinctions.Memory.Spectral
