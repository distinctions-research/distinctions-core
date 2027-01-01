module

public import Distinctions.Flight.Stability
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-!
# Conserved cubic flight stresses

The input is four momentum columns and a covector. No division by a
projection is needed for conservation. The common scalar window can include
a smoothing or a translation. The last results hold for arbitrary linear
screen measurements on the tensor.
-/
noncomputable section
namespace Distinctions.Radiation

abbrev Four := Fin 4 → ℂ
abbrev Tensor := Fin 4 → Four
abbrev Readout := Tensor →ₗ[ℂ] ℂ

def proj (k : Four) (P : Tensor) (l : Fin 4) := ∑ i, k i * P i l

def cubic (d a : Four) :=
  d 1*d 2*d 3*a 0 + d 0*d 2*d 3*a 1 - d 0*d 1*d 3*a 2 - d 0*d 1*d 2*a 3

def stress (w : ℂ) (d : Four) (P : Tensor) : Tensor :=
  fun i j => w * cubic d (fun l => P i l * P j l)

theorem symmetric (w : ℂ) (d : Four) (P : Tensor) (i j : Fin 4) :
    stress w d P i j = stress w d P j i := by simp [stress,mul_comm]

def contract (k : Four) (j : Fin 4) : Readout where
  toFun J := ∑ i, k i * J i j
  map_add' := by intro x y; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by intro c x; simp [Finset.mul_sum,mul_left_comm]

theorem conserved (w : ℂ) (k : Four) (P : Tensor)
    (hc : ∀ j, P j 0 + P j 1 = P j 2 + P j 3) (j : Fin 4) :
    contract k j (stress w (proj k P) P) = 0 := by
  let d := proj k P
  have h (l : Fin 4) (a : ℂ) :
      (∑ i, k i * (a * (P i l * P j l))) = a * (d l * P j l) := by
    simp only [d,proj,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  change (∑ i, k i * (w * cubic d (fun l => P i l * P j l))) = 0
  simp only [cubic,mul_sub,mul_add,← mul_assoc w,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [h,h,h,h]
  linear_combination w * d 0 * d 1 * d 2 * d 3 * hc j

def atEntry (i j : Fin 4) : Readout where
  toFun J := J i j
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def energy := atEntry 0 0
def trace := energy - atEntry 1 1 - atEntry 2 2 - atEntry 3 3
def plus := atEntry 1 1 - atEntry 2 2
def cross := atEntry 1 2 + atEntry 2 1

def minor (A B : Readout) (X Y : Tensor) := A X * B Y - A Y * B X

def pulse (A B : Readout) (X Y Z : Tensor) : Tensor :=
  minor A B Y Z • X + minor A B Z X • Y + minor A B X Y • Z

theorem read_pulse (L A B : Readout) (X Y Z : Tensor) :
    L (pulse A B X Y Z) = minor A B Y Z * L X + minor A B Z X * L Y +
      minor A B X Y * L Z := by simp [pulse]

theorem dark (A B : Readout) (X Y Z : Tensor) :
    A (pulse A B X Y Z) = 0 ∧ B (pulse A B X Y Z) = 0 := by
  constructor <;> rw [read_pulse] <;> unfold minor <;> ring

theorem retained {L : Readout} {A B : Readout} {X Y Z : Tensor} (hx : L X = 0)
    (hy : L Y = 0) (hz : L Z ≠ 0) (hm : minor A B X Y ≠ 0) :
    L (pulse A B X Y Z) ≠ 0 := by
  rw [read_pulse,hx,hy,mul_zero,mul_zero,zero_add,zero_add]
  exact mul_ne_zero hm hz

theorem pulse_conserved (k : Four) (A B : Readout) {X Y Z : Tensor}
    (hx : ∀ j, contract k j X = 0) (hy : ∀ j, contract k j Y = 0)
    (hz : ∀ j, contract k j Z = 0) (j : Fin 4) : contract k j (pulse A B X Y Z) = 0 := by
  simp [read_pulse,hx,hy,hz]

end Distinctions.Radiation
