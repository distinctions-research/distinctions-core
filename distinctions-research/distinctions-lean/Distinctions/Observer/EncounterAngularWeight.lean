module

public import Distinctions.Observer.EncounterAngularMarginals

@[expose] public section

/-!
# Detecting the lost correlation

The projection accepts the singlet row and the scalar angular
column. In the three by three block only the coherent scalar survives.
Its contribution depends on every matrix element between |ii⟩ and
|jj⟩, including those away from the diagonal.
-/

noncomputable section
namespace Distinctions.Observer.EncounterAngular
open Matrix Finset

theorem basis_entry (i a j b : Ix) :
    entry (basis i a) j b = if j = i ∧ b = a then 1 else 0 := by
  cases i <;> cases a <;> cases j <;> cases b <;> simp [basis,entry,basisVec,unit]

theorem read_unit (i a : Axis) : read (unit i a) = if i = a then scale else 0 := by
  simp [read,trace,diag_apply,unit,ite_and,eq_comm]

theorem corner (i a j b : Axis) :
    entry (project (basis (some i) (some a))) (some j) (some b) =
      if i = a ∧ j = b then 1/3 else 0 := by
  simp [project,pack,take,basis,entry,read_unit,scalar,Matrix.one_apply]
  by_cases h : i = a <;> by_cases g : j = b <;> simp [h,g,scale_sq]

def tr (ρ : Density) := ∑ i, ∑ a, ρ i a i a
def test (ρ : Density) (F : Arm → Arm) :=
  ∑ i, ∑ a, ∑ j, ∑ b, ρ i a j b * entry (F (basis i a)) j b

theorem corner_sum (ρ : Density) (i : Axis) :
    (∑ a : Axis, ∑ j, ∑ b, ρ (some i) (some a) j b *
      entry (project (basis (some i) (some a))) j b) =
    ∑ j : Axis, ρ (some i) (some i) (some j) (some j) * (1/3) := by
  simp only [Fintype.sum_option,corner,ite_and]
  simp [project,take,pack,basis,entry,ite_and]

theorem block (ρ : Density) :
    test ρ project = spin ρ none none + orbit ρ none none - ρ none none none none +
      ∑ i : Axis, ∑ j : Axis, ρ (some i) (some i) (some j) (some j) * (1/3) := by
  have row (a : Ix) : project (basis none a) = basis none a := by
    cases a <;> simp [project,take,pack,basis,read]
  have col (i : Ix) : project (basis i none) = basis i none := by
    cases i <;> simp [project,take,pack,basis,read]
  rw [test,Fintype.sum_option]
  have low (i : Axis) :
      (∑ a, ∑ j, ∑ b, ρ (some i) a j b * entry (project (basis (some i) a)) j b) =
      ρ (some i) none (some i) none + ∑ j : Axis,
        ρ (some i) (some i) (some j) (some j) * (1/3) := by
    rw [Fintype.sum_option,corner_sum]
    simp [col,basis_entry,ite_and]
  simp only [low,row,basis_entry,ite_and,Finset.sum_add_distrib]
  rw [spin,orbit,Fintype.sum_option (f := fun i => ρ i none i none)]
  simp
  ring

theorem paired_weight : test paired project = 1 := by
  have h : paired none none none none = 0 := by
    simp [paired,Fintype.sum_option,returned_none,returned_some,entry]
  rw [block,spin_marginal,orbit_marginal,h]
  norm_num [spinMass,orbitMass,paired_entries,Axis]

theorem crossed_weight : test crossed project = 7/9 := by
  rw [block,same_spin,same_orbit,spin_marginal,orbit_marginal]
  norm_num [crossed_entries,spinMass,orbitMass,Axis,ite_and]

end Distinctions.Observer.EncounterAngular
