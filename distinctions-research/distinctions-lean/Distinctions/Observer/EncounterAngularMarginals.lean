module

public import Distinctions.Observer.EncounterAngularPair

@[expose] public section

/-!
# Separating the returned records

Launch a scalar angular vector and a uniform mixture of the four
spin basis states. Compute the full outgoing density and both
reduced densities. Exchanging one angular record with a statistically
independent return has the same two reductions.
-/

noncomputable section
namespace Distinctions.Observer.EncounterAngular

open Matrix Finset

abbrev Density := Ix → Ix → Ix → Ix → ℂ

def basisVec (i : Axis) : Vec := fun j => if j = i then 1 else 0

def basis : Ix → Ix → Arm
  | none,none => (1,0,0,0)
  | some i,none => (0,basisVec i,0,0)
  | none,some a => (0,0,basisVec a,0)
  | some i,some a => (0,0,0,unit i a)

def returned (i : Ix) := move (basis i none)

theorem returned_none : returned none = (0,0,0,scalar) := by
  rw [returned,basis,action]
  simp [read]

theorem returned_some (i : Axis) : returned (some i) = (0,0,basisVec i,0) := by
  rw [returned,basis,action]
  simp [read]

def paired : Density := fun i a j b =>
  (∑ k, entry (returned k) i a * star (entry (returned k) j b)) / 4

def spin (ρ : Density) (i j : Ix) := ∑ a, ρ i a j a
def orbit (ρ : Density) (a b : Ix) := ∑ i, ρ i a i b

def spinMass : Ix → ℂ
  | none => 3/4
  | some _ => 1/12

def orbitMass : Ix → ℂ
  | none => 0
  | some _ => 1/3

theorem paired_entries (i j a b : Axis) :
    paired (some i) (some a) (some j) (some b) =
      if i = a ∧ j = b then 1/12 else 0 := by
  have h : (starRingEnd ℂ) scale = scale := scale_real
  simp [paired,Fintype.sum_option,returned_none,returned_some,entry,scalar,
    Matrix.one_apply,h]
  split_ifs <;> simp_all [scale_sq]
  norm_num

theorem paired_scalar (a b : Axis) :
    paired none (some a) none (some b) = if a = b then 1/4 else 0 := by
  simp [paired,Fintype.sum_option,returned_none,returned_some,entry,basisVec]
  split <;> simp_all

theorem spin_marginal (i j : Ix) : spin paired i j = if i = j then spinMass i else 0 := by
  cases i <;> cases j
  · simp [spin,Fintype.sum_option,paired_scalar,spinMass,Axis]
    norm_num [paired,Fintype.sum_option,returned_none,returned_some,entry]
  · simp [spin,paired,Fintype.sum_option,returned_none,returned_some,entry]
  · simp [spin,paired,Fintype.sum_option,returned_none,returned_some,entry]
  · simp [spin,Fintype.sum_option,paired_entries,spinMass,ite_and]
    simp [paired,Fintype.sum_option,returned_none,returned_some,entry,eq_comm]

theorem orbit_marginal (a b : Ix) : orbit paired a b = if a = b then orbitMass a else 0 := by
  cases a <;> cases b
  · simp [orbit,paired,Fintype.sum_option,returned_none,returned_some,entry,orbitMass]
  · simp [orbit,paired,Fintype.sum_option,returned_none,returned_some,entry]
  · simp [orbit,paired,Fintype.sum_option,returned_none,returned_some,entry]
  · simp [orbit,Fintype.sum_option,paired_entries,paired_scalar,orbitMass,ite_and]
    split <;> norm_num [*]

def crossed : Density := fun i a j b => spin paired i j * orbit paired a b

theorem crossed_entries (i a j b : Ix) :
    crossed i a j b = if i = j ∧ a = b then spinMass i * orbitMass a else 0 := by
  rw [crossed,spin_marginal,orbit_marginal]
  by_cases h : i = j <;> by_cases g : a = b <;> simp [h,g]

theorem same_spin (i j : Ix) : spin crossed i j = spin paired i j := by
  have h : ∑ a, orbit paired a a = 1 := by
    norm_num [orbit_marginal,Fintype.sum_option,orbitMass,Axis]
  rw [spin]
  simp only [crossed,← Finset.mul_sum,h,mul_one]

theorem same_orbit (a b : Ix) : orbit crossed a b = orbit paired a b := by
  have h : ∑ i, spin paired i i = 1 := by
    norm_num [spin_marginal,Fintype.sum_option,spinMass,Axis]
  rw [orbit]
  simp only [crossed,← Finset.sum_mul,h,one_mul]

end Distinctions.Observer.EncounterAngular
