module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

/-!
# Analytic averages without differentiation under the integral

A finite sum of continuous coefficients times analytic functions can be
averaged term by term. The class is closed under products. In particular
it includes any polynomial in the coordinates of a moving linear image.
-/

noncomputable section
namespace Distinctions.Memory.Orbit
open MeasureTheory

variable {G E : Type*} [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive Split : (G → E → ℝ) → Prop
  | term (a : G → ℝ) (b : E → ℝ) (ha : Continuous a) (hb : ∀ x, AnalyticAt ℝ b x) :
      Split (fun g x => a g * b x)
  | add {f h} : Split f → Split h → Split (fun g x => f g x + h g x)

namespace Split
variable {f h : G → E → ℝ}

theorem const (c : ℝ) : Split (fun _ : G => fun _ : E => c) := by
  simpa using term (fun _ : G => (1:ℝ)) (fun _ : E => c) continuous_const
    (fun _ => analyticAt_const)

theorem mul (hf : Split f) (hh : Split h) : Split (fun g x => f g x * h g x) := by
  induction hf with
  | term a b ha hb =>
    induction hh with
    | term c d hc hd =>
      simpa only [mul_mul_mul_comm] using term (fun g => a g * c g) (fun x => b x * d x)
        (ha.mul hc) (fun x => (hb x).mul (hd x))
    | add h₁ h₂ ih₁ ih₂ => simpa only [mul_add] using ih₁.add ih₂
  | add h₁ h₂ ih₁ ih₂ => simpa only [add_mul] using ih₁.add ih₂

theorem sub (hf : Split f) (hh : Split h) : Split (fun g x => f g x - h g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((const (-1)).mul hh)

theorem pow (hf : Split f) (n : ℕ) : Split (fun g x => (f g x)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (G:=G) (E:=E) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) (f : ι → G → E → ℝ) (hf : ∀ i, Split (f i)) :
    Split (fun g x => ∑ i ∈ s, f i g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (G:=G) (E:=E) 0)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

theorem continuous (hf : Split f) (x : E) : Continuous (fun g => f g x) := by
  induction hf with
  | term a b ha _ => exact ha.mul continuous_const
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem average [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hf : Split f) (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (x : E) :
    AnalyticAt ℝ (fun z => ∫ g, f g z ∂μ) x := by
  induction hf with
  | term a b ha hb =>
    simp only [integral_mul_const]
    exact analyticAt_const.mul (hb x)
  | @add f h hf hh ih₁ ih₂ =>
    have he (z : E) : (∫ g, f g z + h g z ∂μ) =
        (∫ g, f g z ∂μ) + ∫ g, h g z ∂μ :=
      integral_add ((hf.continuous z).integrable_of_hasCompactSupport (.of_compactSpace _))
        ((hh.continuous z).integrable_of_hasCompactSupport (.of_compactSpace _))
    simp_rw [he]
    exact ih₁.add ih₂

theorem coord [FiniteDimensional ℝ E] (L : G → E →ₗ[ℝ] E)
    (hc : ∀ x, Continuous fun g => L g x) (ℓ : E →ₗ[ℝ] ℝ) :
    Split (fun g x => ℓ (L g x)) := by
  let b := Module.finBasis ℝ E
  have he : (fun g x => ℓ (L g x)) =
      fun g x => ∑ i, ℓ (L g (b i)) * b.repr x i := by
    funext g x
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  rw [he]
  refine sum _ (fun i g x => ℓ (L g (b i)) * b.repr x i) (fun i => ?_)
  exact term (fun g => ℓ (L g (b i))) (fun x => b.repr x i)
    (ℓ.continuous_of_finiteDimensional.comp (hc _))
    (fun x => (LinearMap.toContinuousLinearMap (b.coord i)).analyticAt x)

end Split
end Distinctions.Memory.Orbit
