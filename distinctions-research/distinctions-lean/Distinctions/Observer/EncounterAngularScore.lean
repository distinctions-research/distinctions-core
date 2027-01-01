module

public import Distinctions.Observer.EncounterAngularWeight

@[expose] public section

/-!
# Assignment errors after independently replacing angular records

The relative antisymmetric work amplitude is obtained by tracing
the two pulses and the intervening conversion against the input
density, with the conversion undone. Two independently sampled
arms give the product of those traces. The score is the wrong-order
weight for two distinct orthogonal job labels.
-/

noncomputable section
namespace Distinctions.Observer.EncounterAngular

open Finset

def overlap (ρ : Density) (z : ℂ) :=
  test ρ (fun s => move (visit z (move (visit z s))))

theorem trace_formula (ρ : Density) (z : ℂ) :
    overlap ρ z = tr ρ + (z-1) * test ρ project := by
  have diag : test ρ id = tr ρ := by
    simp [tr,test,basis_entry,ite_and]
  rw [← diag]
  simp only [overlap,test,relative,entry_sum,entry_scale,id_eq,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem ordinary (z : ℂ) : overlap paired z = z := by
  have h : tr paired = 1 := by
    change ∑ i, spin paired i i = 1
    norm_num [spin_marginal,Fintype.sum_option,spinMass,Axis]
  rw [trace_formula,h,paired_weight]
  ring

theorem replaced (z : ℂ) : overlap crossed z = (2+7*z)/9 := by
  have h : tr crossed = 1 := by
    change ∑ i, spin crossed i i = 1
    norm_num [same_spin,spin_marginal,Fintype.sum_option,spinMass,Axis]
  rw [trace_formula,h,crossed_weight]
  ring

def wrong (ρ σ : Density) (a b d : Bool) : ℝ :=
  (1-(target a b * (overlap ρ (phase (a ^^ d)) * overlap σ (phase (b ^^ d)))).re)/2

theorem losses (a b d : Bool) :
    wrong paired paired a b d = 0 ∧
    wrong paired crossed a b d = 1/9 ∧
    wrong crossed paired a b d = 1/9 ∧
    wrong crossed crossed a b d = if a = b then 2/9 else 14/81 := by
  simp only [wrong,ordinary,replaced]
  cases a <;> cases b <;> cases d <;> norm_num [phase,target,Complex.mul_re,Complex.mul_im,
    div_eq_mul_inv,Complex.inv_re,Complex.inv_im,Complex.normSq_apply]

end Distinctions.Observer.EncounterAngular
