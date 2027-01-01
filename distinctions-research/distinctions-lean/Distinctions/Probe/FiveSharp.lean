module

public import Distinctions.Probe.FiveFair

@[expose] public section

/-!
# Five-pattern sharpness for probability tables

Pass directly from the four probabilities of each binary experiment
to the kernel used by the reversible detector. The same even powers
that implement the calibrations give doubling ratio sixteen and a
normalized fourth difference tending to twenty-four.
-/

noncomputable section
namespace Distinctions.Probe.Fair
open Real Filter Topology Five

variable {X Y : Type}

def correlation (P : X → Bool → Y → Bool → ℝ) (x : X) (y : Y) :=
  P x true y true + P x false y false - P x true y false - P x false y true

theorem correlation_table (C : X → Y → ℝ) : correlation (table C) = C := by
  funext x y
  simp [correlation,table,sign]
  ring

structure FairTable (P : X → Bool → Y → Bool → ℝ) : Prop where
  nonnegative : ∀ x a y b, 0 ≤ P x a y b
  first : ∀ x y b, P x true y b + P x false y b = 1/2
  second : ∀ x y a, P x a y true + P x a y false = 1/2

variable {P : X → Bool → Y → Bool → ℝ}

theorem FairTable.bound (h : FairTable P) (x : X) (y : Y) :
    |correlation P x y| ≤ 1 := by
  rw [abs_le,correlation]
  constructor <;> linarith only [h.first x y true,h.first x y false,
    h.nonnegative x true y true, h.nonnegative x false y false,
    h.nonnegative x true y false, h.nonnegative x false y true]

theorem FairTable.recover (h : FairTable P) : table (correlation P) = P := by
  funext x a y b
  cases a <;> cases b <;> norm_num [table,sign,correlation] <;>
    linarith only [h.first x y true,h.first x y false,h.second x y true,h.second x y false]

def reference (t : ℝ) := sin t ^ 4

def doubling (t : ℝ) := reference (2*t) / reference t

def fourth (t : ℝ) :=
  (reference (4*t) - 4*reference (3*t) + 6*reference (2*t) - 4*reference t) / reference t

private def diagnostic (c s : ℝ) :=
  (4*c*(2*c^2-1))^4 - 4*(3-4*s^2)^4 + 6*(2*c)^4 - 4

theorem doubling_eq {t : ℝ} (h : sin t ≠ 0) : doubling t = (2*cos t)^4 := by
  rw [doubling,reference,reference,Real.sin_two_mul]
  field_simp
  ring

private theorem fourth_eq {t : ℝ} (h : sin t ≠ 0) :
    fourth t = diagnostic (cos t) (sin t) := by
  have h4 : sin (4*t) = sin t * (4*cos t*(2*cos t^2-1)) := by
    rw [show 4*t = 2*(2*t) by ring, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
    ring
  have h3 : sin (3*t) = sin t * (3-4*sin t^2) := by rw [Real.sin_three_mul]; ring
  unfold fourth reference diagnostic
  rw [h4,h3,Real.sin_two_mul, div_eq_iff (pow_ne_zero _ h)]
  ring

theorem diagnostic_limits {t : ℕ → ℝ} (hn : ∀ n, sin (t n) ≠ 0)
    (hc : Tendsto (fun n => cos (t n)) atTop (𝓝 1))
    (hs : Tendsto (fun n => sin (t n)) atTop (𝓝 0)) :
    Tendsto (fun n => doubling (t n)) atTop (𝓝 16) ∧
    Tendsto (fun n => fourth (t n)) atTop (𝓝 24) := by
  constructor
  · simp only [fun n => doubling_eq (hn n)]
    convert (hc.const_mul 2).pow 4 using 2
    norm_num
  · have hd : Continuous (fun z : ℝ × ℝ => diagnostic z.1 z.2) := by
      unfold diagnostic
      fun_prop
    have ht := (hd.tendsto _).comp (hc.prodMk_nhds hs)
    rw [show diagnostic 1 0 = 24 by norm_num [diagnostic]] at ht
    exact ht.congr' (Eventually.of_forall fun n => (fourth_eq (hn n)).symm)

variable [Fintype X] [DecidableEq X]

/-- Direct statement with no a priori correlation parametrization. -/
theorem FairTable.sharpness (h : FairTable P) :
    ∃ k, Certified (correlation P) (√2 * π) k ∧
      table (correlation P) = P ∧
      Tendsto (fun n => doubling (phase (√2 * π) k n)) atTop (𝓝 16) ∧
      Tendsto (fun n => fourth (phase (√2 * π) k n)) atTop (𝓝 24) := by
  obtain ⟨k,hk⟩ := five_patterns _ h.bound
  refine ⟨k,hk,h.recover,diagnostic_limits ?_ hk.cos_limit hk.sin_limit⟩
  intro n
  exact sqrt_two_step _ (ne_of_gt (mul_pos (by decide) (hk.powers n)))


/-- The four equally weighted comparisons of §3. Each term already
contains the denominator of four times the single-pulse rate. -/
def averaged {I : Type} [Zero I] [DecidableEq I] [Fintype I]
    (F G : Frame I) (K : I → I → ℝ) (t : ℝ) :=
  (comparison F G K t + comparison G F K t +
    comparison F G K (-t) + comparison G F K (-t)) / 4

private theorem average_limit {f g : ℝ → ℝ} {t : ℕ → ℝ} {a : ℝ}
    (hp : Tendsto (fun n => f (t n)) atTop (𝓝 a) ∧ Tendsto (fun n => g (t n)) atTop (𝓝 a))
    (hm : Tendsto (fun n => f (-t n)) atTop (𝓝 a) ∧ Tendsto (fun n => g (-t n)) atTop (𝓝 a)) :
    Tendsto (fun n => (f (t n) + g (t n) + f (-t n) + g (-t n)) / 4) atTop (𝓝 a) := by
  have h := (((hp.1.add hp.2).add hm.1).add hm.2).div_const 4
  rwa [show (a+a+a+a)/4 = a by ring] at h

variable {C : X → Y → ℝ} {θ : ℝ} {k : ℕ → ℤ}

theorem Certified.calibration (h : Certified C θ k) (x : X) (a : Bool) (y : Y) (b : Bool) :
    Tendsto (fun n => averaged base (gate x a) (kernel C (y,b)) (phase θ k n))
      atTop (𝓝 (table C x a y b)) := by
  refine average_limit (f := comparison base (gate x a) (kernel C (y,b)))
    (g := comparison (gate x a) base (kernel C (y,b))) (t := phase θ k)
    ⟨h.comparison_forward x a y b, h.comparison_reverse x a y b⟩ ?_
  refine weak_readout C (t := fun n => -phase θ k n) ?_ ?_ ?_ x a y b
  · intro n he
    have hp := h.positive n
    simp only [Real.sin_neg,neg_eq_zero] at he
    simp [he] at hp
  · simpa using h.cos_limit
  · simpa using h.sin_limit.neg

theorem Certified.ordered (h : Certified C θ k) (x : X) (a a' : Bool) (ha : a ≠ a')
    (d : Y × Bool) :
    Tendsto (fun n => averaged (gate x a) (gate x a') (kernel C d) (phase θ k n))
      atTop (𝓝 (1/2)) := by
  refine average_limit (f := comparison (gate x a) (gate x a') (kernel C d))
    (g := comparison (gate x a') (gate x a) (kernel C d)) (t := phase θ k)
    ⟨h.consistency_limit x a a' ha d, h.consistency_limit x a' a ha.symm d⟩ ?_
  have hn (n : ℕ) : sin (-phase θ k n) ≠ 0 := by
    intro he
    have hp := h.positive n
    simp only [Real.sin_neg, neg_eq_zero] at he
    simp [he] at hp
  have hc : Tendsto (fun n => cos (-phase θ k n)) atTop (𝓝 1) := by simpa using h.cos_limit
  have hs : Tendsto (fun n => sin (-phase θ k n)) atTop (𝓝 0) := by simpa using h.sin_limit.neg
  exact ⟨consistency C hn hc hs x _ _ ha d, consistency C hn hc hs x _ _ ha.symm d⟩

theorem Certified.sum_check (h : Certified C θ k) (x : X) (y : Y) :
    Tendsto (fun n => ∑ a : Bool, ∑ b : Bool,
      averaged (gate x a) (gate x (!a)) (kernel C (y,b)) (phase θ k n)) atTop (𝓝 2) := by
  have he : (∑ _a : Bool, ∑ _b : Bool, (1/2 : ℝ)) = 2 := by norm_num
  rw [← he]
  exact tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun b _ =>
    h.ordered x a _ (by cases a <;> decide) (y,b)


/-- Single-pulse calibration, including the two orientations. -/
theorem Certified.single_ratio (h : Certified C θ k) (d : Y × Bool) (n : ℕ) :
    let t := phase θ k n
    (readout (kernel C d) (turn t blank) + readout (kernel C d) (turn (-t) blank)) /
      2 / reference t = 1/2 := by
  dsimp only
  rw [one_pulse, one_pulse, sin_neg, reference]
  have hp := h.positive n
  field_simp
  ring

/-- All products and inverses of the given markers fix both boundaries. -/
def stabilizer (C : X → Y → ℝ) : Subgroup (Move (Label X)) where
  carrier := {g | g blank = blank ∧ ∀ d z, readout (kernel C d) (g z) = readout (kernel C d) z}
  one_mem' := ⟨rfl,fun _ _ => rfl⟩
  mul_mem' := by
    intro g u hg hu
    refine ⟨?_,fun d z => ?_⟩
    · rw [LinearEquiv.mul_apply,hu.1,hg.1]
    · rw [LinearEquiv.mul_apply,hg.2,hu.2]
  inv_mem' := by
    intro g hg
    refine ⟨?_,fun d z => ?_⟩
    · exact g.injective (by rw [← LinearEquiv.mul_apply,mul_inv_cancel,hg.1]; rfl)
    · have h := hg.2 d (g⁻¹ z)
      rw [← LinearEquiv.mul_apply,mul_inv_cancel] at h
      exact h.symm

theorem gate_mem (x : X) (a : Bool) : (gate x a).val.val ∈ stabilizer C :=
  ⟨(gate x a).property,gate_invariant C x a⟩

theorem boundary (g u : stabilizer C) (w : History (Label X)) (d : Y × Bool) :
    readout (kernel C d) ((g.val * w.val * u.val) blank) =
      readout (kernel C d) (w.val blank) := by
  rw [LinearEquiv.mul_apply, u.property.1, LinearEquiv.mul_apply, g.property.2]

end Distinctions.Probe.Fair
