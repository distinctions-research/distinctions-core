module

public import Distinctions.Memory.BanksSeparation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# The shifted quartic detector in §27

Use the same N = ⌈t⁻³⌉ trials for the bare blank and the blank shifted
by π/4. The proof is one-sided as t tends to zero through positive
angles. A direct trigonometric estimate and affinity decay suffice to
prove separation without a Taylor expansion or a concentration bound.
-/

noncomputable section
namespace Distinctions.Memory.Banks.Quartic
open Distinctions.FiniteProbInfo Filter Topology Real

def rate (t : ℝ) := sin t ^ 4

theorem rate_nonneg (t : ℝ) : 0 ≤ rate t := by unfold rate; positivity

theorem rate_le (t : ℝ) : rate t ≤ 1 := by
  unfold rate
  rw [show sin t ^ 4 = |sin t| ^ 4 from ((by decide : Even 4).pow_abs _).symm]
  exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)

theorem rate_le_quartic (t : ℝ) : rate t ≤ t^4 := by
  unfold rate
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) sin_sq_le_sq _

def detector (θ : ℝ) : Law Bool where
  mass b := if b then rate θ else 1-rate θ
  nonneg b := by
    cases b
    · exact sub_nonneg.mpr (rate_le _)
    · exact rate_nonneg _
  total := by rw [Fintype.sum_bool];simp

def phase (θ t : ℝ) : Experiment :=
  ⟨Bool,inferInstance,detector θ,detector (θ+t)⟩

def shifted (t : ℝ) := phase (π/4) t

def trials (t : ℝ) := ⌈1/t^3⌉₊

theorem variation_phase (θ t : ℝ) :
    (phase θ t).variation = |rate (θ+t) - rate θ| := by
  change (∑ b : Bool, |(detector θ).mass b - (detector (θ+t)).mass b|)/2 = _
  rw [Fintype.sum_bool]
  simp only [detector,if_true,Bool.false_eq_true,if_false]
  rw [show 1-rate θ-(1-rate (θ+t)) = rate (θ+t)-rate θ by ring,
    abs_sub_comm (rate θ)]
  ring

theorem shifted_rate (t : ℝ) :
    rate (π/4+t) = (1/2 + sin (2*t)/2)^2 := by
  unfold rate
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sin_sq_eq_half_sub,
    show 2*(π/4+t) = 2*t+π/2 by ring,cos_add_pi_div_two]
  ring

theorem shifted_signal {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    t/2 ≤ (shifted t).variation := by
  have hπ : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_le_four])
  have hs : t ≤ sin (2*t) := by
    have hh := mul_le_sin (x := 2*t) (by positivity) (by linarith [two_le_pi])
    nlinarith [mul_le_mul_of_nonneg_right hπ ht]
  have h0 : rate (π/4) = 1/4 := by
    simpa using (show rate (π/4+0) = 1/4 from by rw [shifted_rate];norm_num)
  rw [shifted,variation_phase,shifted_rate,h0]
  exact le_trans (by nlinarith [sq_nonneg (sin (2*t))]) (le_abs_self _)

theorem shifted_loss {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    t^2 / 8 ≤ (shifted t).loss := by
  have hh := pow_le_pow_left₀ (show 0 ≤ t/2 by positivity) (shifted_signal ht ht') 2
  unfold Experiment.loss
  nlinarith only [hh,(shifted t).variation_sq,sq_nonneg (1-(shifted t).affinity)]

theorem exposure {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    (trials t : ℝ)*rate t ≤ 2*t := by
  have hN : (trials t : ℝ) < 1/t^3+1 := Nat.ceil_lt_add_one (by positivity)
  have hsmall : t^3 ≤ 1 := pow_le_one₀ ht.le (by linarith)
  calc
    _ ≤ (1/t^3+1)*t^4 := mul_le_mul hN.le (rate_le_quartic t) (rate_nonneg t) (by positivity)
    _ = t + t*t^3 := by field_simp; ring
    _ ≤ _ := by nlinarith

theorem reliable_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    1-8*t ≤ ((shifted t).repeatSlot (trials t)).variation := by
  apply le_trans _ ((shifted t).repeatSlot (trials t)).loss_le_variation
  apply sub_le_sub_left
  apply (affinity_decay _ _).trans
  have hp := (shifted t).loss_nonneg
  rw [div_le_iff₀ (by positivity)]
  have hN : 1/t^3 ≤ (trials t:ℝ) := Nat.le_ceil _
  have hL := shifted_loss ht.le ht'
  have hh : 1 ≤ 8*t*((trials t:ℝ)*(shifted t).loss) := by
    have hu := mul_le_mul hN hL (show 0 ≤ t^2/8 by positivity) (Nat.cast_nonneg _)
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (show 0 ≤ 8*t by positivity))
    exact le_of_eq (by field_simp;ring)
  linarith

private theorem small_angle : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ 1/2 :=
  Ioc_mem_nhdsGT (by norm_num)

theorem dark_limit :
    Tendsto (fun t => (trials t : ℝ)*rate t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ht.const_mul 2 : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝 0))
    (Eventually.of_forall (fun t => mul_nonneg (Nat.cast_nonneg _) (rate_nonneg _)))
    (small_angle.mono fun _ h => exposure h.1 h.2)

theorem shifted_limit :
    Tendsto (fun t => ((shifted t).repeatSlot (trials t)).guess)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun t : ℝ => 1-8*t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (ht.const_mul 8).const_sub 1
  have hv : Tendsto (fun t => ((shifted t).repeatSlot (trials t)).variation)
      (𝓝[>] (0:ℝ)) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
      (small_angle.mono fun _ h => reliable_bound h.1 h.2)
      (Eventually.of_forall fun _ => Experiment.variation_le_one _)
  have hg := (hv.const_add 1).div_const 2
  norm_num at hg
  exact hg

open Finset

private theorem point_mass (E : Experiment) (z : E.Ω) (hz : E.blank.mass z = 1) :
    E.variation = 1-E.pulse.mass z := by
  classical
  have ha := sum_erase_add univ E.blank.mass (mem_univ z)
  rw [hz,E.blank.total] at ha
  have hb := sum_erase_add univ E.pulse.mass (mem_univ z)
  rw [E.pulse.total] at hb
  have ht := single_le_sum (s := univ) (f := E.pulse.mass)
    (fun i _ => E.pulse.nonneg i) (mem_univ z)
  rw [E.pulse.total] at ht
  have he := (sum_eq_zero_iff_of_nonneg (s := univ.erase z) (f := E.blank.mass)
    (fun i _ => E.blank.nonneg i)).mp (by linarith)
  have hs : (∑ i ∈ univ.erase z, |E.blank.mass i - E.pulse.mass i|) =
      ∑ i ∈ univ.erase z, E.pulse.mass i := by
    apply sum_congr rfl
    intro i hi
    rw [he i hi,zero_sub,abs_neg,abs_of_nonneg (E.pulse.nonneg i)]
  rw [Experiment.variation,← sum_erase_add _ _ (mem_univ z),hs,hz,
    abs_of_nonneg (sub_nonneg.mpr ht)]
  linarith

/-- In the bare experiment the transcript with no clicks has probability
one under identity and (1−q)ᴺ under the pulse. -/
theorem no_click (t : ℝ) (n : ℕ) :
    ∃ z : ((phase 0 t).repeatSlot n).Ω,
      ((phase 0 t).repeatSlot n).blank.mass z = 1 ∧
      ((phase 0 t).repeatSlot n).pulse.mass z = (1-rate t)^n := by
  induction n with
  | zero =>
    exact ⟨(),rfl,(pow_zero _).symm⟩
  | succ n ih =>
    obtain ⟨z,hb,hp⟩ := ih
    rw [Experiment.repeatSlot]
    refine ⟨⟨false,z⟩,?_,?_⟩
    · change (1-rate 0) * ((phase 0 t).repeatSlot n).blank.mass z = 1
      simp [hb,rate]
    · change (1-rate (0+t)) * ((phase 0 t).repeatSlot n).pulse.mass z = _
      rw [zero_add,hp,pow_succ']

theorem ordinary_advantage (t : ℝ) (n : ℕ) :
    ((phase 0 t).repeatSlot n).variation = 1-(1-rate t)^n ∧
      ((phase 0 t).repeatSlot n).variation ≤ n*rate t := by
  obtain ⟨z,hb,hp⟩ := no_click t n
  rw [point_mass _ z hb,hp]
  refine ⟨rfl,?_⟩
  have hh := one_add_mul_le_pow (a := -rate t) (by linarith [rate_le t]) n
  rw [← sub_eq_add_neg] at hh
  linarith

theorem ordinary_limit :
    Tendsto (fun t => ((phase 0 t).repeatSlot (trials t)).guess)
      (𝓝[>] (0:ℝ)) (𝓝 (1/2)) := by
  have hv : Tendsto (fun t => ((phase 0 t).repeatSlot (trials t)).variation)
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds dark_limit
      (fun _ => Experiment.variation_nonneg _) (fun t => (ordinary_advantage t _).2)
  simpa only [Experiment.guess,add_zero] using (hv.const_add 1).div_const 2

/-- One budget distinguishes the shifted detector reliably while the
ordinary detector tends to chance. -/
theorem quartic_separation :
    Tendsto (fun t => (trials t : ℝ)*rate t) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun t => ((phase 0 t).repeatSlot (trials t)).guess)
      (𝓝[>] (0:ℝ)) (𝓝 (1/2)) ∧
    Tendsto (fun t => ((shifted t).repeatSlot (trials t)).guess)
      (𝓝[>] (0:ℝ)) (𝓝 1) :=
  ⟨dark_limit,ordinary_limit,shifted_limit⟩

end Distinctions.Memory.Banks.Quartic
