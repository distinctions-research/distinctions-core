module

public import Distinctions.Probe.Five
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Quartic readout on two finite classes of labels

*One Local Probe* §§19–21 and 22D. The coordinates x and y are the
nonblank amplitudes on the two classes. A sign-weighted kernel encodes
a remote outcome. Its entries may be any real numbers in [-1,1].
-/

namespace Distinctions.Probe.Quartic
noncomputable section

variable {I : Type*} [Fintype I]

def energy (x : I → ℝ) := ∑ i, x i ^ 2

def mixed (K : I → I → ℝ) (x y : I → ℝ) :=
  ∑ i, ∑ j, K i j * x i ^ 2 * y j ^ 2

def click (K : I → I → ℝ) (x y : I → ℝ) :=
  (energy x ^ 2 + energy y ^ 2 + 2 * mixed K x y) / 2

def total (x y : I → ℝ) := energy x ^ 2 + energy y ^ 2

theorem energy_nonneg (x : I → ℝ) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mixed_bound {K : I → I → ℝ} (hK : ∀ i j, |K i j| ≤ 1) (x y : I → ℝ) :
    |mixed K x y| ≤ energy x * energy y := by
  unfold energy mixed
  rw [Finset.sum_mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  simp only [abs_mul, abs_of_nonneg (sq_nonneg (x i)), abs_of_nonneg (sq_nonneg (y j))]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hK i j) (sq_nonneg (x i))) (sq_nonneg (y j))

theorem click_bounds {K : I → I → ℝ} (hK : ∀ i j, |K i j| ≤ 1) (x y : I → ℝ)
    (hn : energy x + energy y ≤ 1) : 0 ≤ click K x y ∧ click K x y ≤ 1/2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (mixed_bound hK x y)
  unfold click
  have ht := pow_le_pow_left₀ (add_nonneg (energy_nonneg x) (energy_nonneg y)) hn 2
  constructor
  · nlinarith only [hl,sq_nonneg (energy x - energy y)]
  · nlinarith only [hu,ht]

/-- Bob remains fair, and summing over his outcomes removes the remote
setting altogether. -/
theorem nonsignalling (K : I → I → ℝ) (x y : I → ℝ) :
    click K x y + click (-K) x y = total x y ∧
    click K x y + (1/2 - click K x y) = 1/2 := by
  have hn : mixed (-K) x y = -mixed K x y := by simp [mixed, ← Finset.sum_neg_distrib]
  rw [click, click, hn, total]
  constructor <;> ring

theorem exchange {K : I → I → ℝ} (hs : ∀ i j, K i j = K j i) (x y : I → ℝ) :
    click K y x = click K x y := by
  have hm : mixed K y x = mixed K x y := by
    unfold mixed
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hs j i]
      ring
  rw [click, click, hm]
  ring

/-- A simultaneous relabelling preserving the pair kernel leaves the
entire joint readout unchanged. -/
theorem relabel {K : I → I → ℝ} (p : I ≃ I) (h : ∀ i j, K (p i) (p j) = K i j)
    (x y : I → ℝ) : click K (x ∘ p) (y ∘ p) = click K x y := by
  have he (z : I → ℝ) : energy (z ∘ p) = energy z := p.sum_comp (fun i => z i ^ 2)
  have hm : mixed K (x ∘ p) (y ∘ p) = mixed K x y := by
    refine Fintype.sum_equiv p _ _ fun i => Fintype.sum_equiv p _ _ fun j => ?_
    simp [h]
  rw [click, click, he, he, hm]

/-- One linear form per coordinate when a rotation is inserted between
fixed linear histories. -/
def line (a b : I → ℝ) (c s : ℝ) : I → ℝ := fun i => a i * c + b i * s

private def terms (a b d e : I → ℝ) (i j : I) :=
  Five.expand ![a i, a i, d j, d j] ![b i, b i, e j, e j]

omit [Fintype I] in
private theorem terms_eval (a b d e : I → ℝ) (i j : I) (c s : ℝ) :
    (line a b c s i)^2 * (line d e c s j)^2 =
      ∑ k, terms a b d e i j k * Five.mon c s k := by
  rw [terms, Five.expand_eq]
  simp [line, Fin.prod_univ_succ]
  ring

def coefficients (K : I → I → ℝ) (a b d e : I → ℝ) (k : Five.Index) :=
  ∑ i, ∑ j, (terms a b a b i j k + terms d e d e i j k +
    2 * K i j * terms a b d e i j k) / 2

theorem click_expansion (K : I → I → ℝ) (a b d e : I → ℝ) (c s : ℝ) :
    click K (line a b c s) (line d e c s) =
      ∑ k, coefficients K a b d e k * Five.mon c s k := by
  have he (x y : I → ℝ) :
      click K x y = ∑ i, ∑ j, (x i ^ 2 * x j ^ 2 + y i ^ 2 * y j ^ 2 +
        2 * K i j * (x i ^ 2 * y j ^ 2)) / 2 := by
    rw [click, pow_two, pow_two, energy, energy, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [mixed, Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_div, mul_assoc]
  rw [he]
  simp only [coefficients, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Five.Index))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset Five.Index))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [terms_eval, terms_eval, terms_eval]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem quartic_rows {C : Type*} (θ : ℝ) (K : C → I → I → ℝ) (a b d e : C → I → ℝ) :
    Five.QuarticRows θ (fun j w =>
      click (K w) (line (a w) (b w) (Real.cos (j*θ)) (Real.sin (j*θ)))
        (line (d w) (e w) (Real.cos (j*θ)) (Real.sin (j*θ)))) :=
  ⟨fun w => coefficients (K w) (a w) (b w) (d w) (e w), fun _ _ => click_expansion _ _ _ _ _ _ _⟩


variable [DecidableEq I]

def atLabel (a : I) (u : ℝ) : I → ℝ := fun i => if i = a then u else 0

@[simp] theorem energy_atLabel (a : I) (u : ℝ) : energy (atLabel a u) = u^2 := by
  simp [energy, atLabel, ite_pow]

theorem mixed_atLabel (K : I → I → ℝ) (a b : I) (u v : ℝ) :
    mixed K (atLabel a u) (atLabel b v) = K a b * u^2 * v^2 := by
  simp [mixed, atLabel, ite_pow, mul_ite, ite_mul]

theorem click_atLabel (K : I → I → ℝ) (a b : I) (u v : ℝ) :
    click K (atLabel a u) (atLabel b v) = (u^4 + v^4 + 2*K a b*u^2*v^2)/2 := by
  rw [click, mixed_atLabel, energy_atLabel, energy_atLabel]
  ring

theorem single (K : I → I → ℝ) (a : I) (u : ℝ) :
    click K (atLabel a u) 0 = u^4/2 := by
  have h : atLabel a 0 = 0 := by ext; simp [atLabel]
  simpa [h] using click_atLabel K a a u 0

theorem same_class {a b : I} (h : a ≠ b) (u v : ℝ) :
    total 0 (atLabel a u + atLabel b v) = (u^2 + v^2)^2 := by
  have he : energy (atLabel a u + atLabel b v) = energy (atLabel a u) + energy (atLabel b v) := by
    unfold energy
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = a
    · simp [atLabel, hi, h]
    · simp [atLabel, hi]
  rw [total, he, energy_atLabel, energy_atLabel]
  simp [energy]

end
end Distinctions.Probe.Quartic
