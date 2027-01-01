module

public import Std

@[expose] public section

/-!
# Two work channels, one cone

Integer couplings represent rational strengths after a common rescaling.
The speed function gives twice the characteristic speed, in the same
units. Here we separate the envelope selection test from the continuum
limit. The latter needs the hypotheses in Recursion LXVI, pp. 47–48.
-/
namespace Cone

/-- The reduced coefficient of the edit that flips both endpoints.
    Equal signs undergo pair conversion. Opposite signs undergo exchange. -/
def edge (J h : Int) (a b : Bool) : Int := if a = b then h else J

def creates (J h : Int) := edge J h false false ≠ 0

def speed (a : Int) := 3*a.natAbs

def common (J h : Int) := speed (J+h) = speed (J-h) ∧ speed (J+h) ≠ 0

theorem sign_block (J h : Int) (a b : Bool) :
    2 * edge J h a b =
      (J+h) - (J-h) * (if a = b then 1 else -1) := by
  unfold edge
  split <;> omega

theorem equal (J h : Int) :
    speed (J+h) = speed (J-h) ↔ J*h = 0 := by
  rw [Int.mul_eq_zero]
  unfold speed
  omega

theorem common_iff (J h : Int) :
    common J h ↔ (J = 0 ∧ h ≠ 0) ∨ (h = 0 ∧ J ≠ 0) := by
  unfold common
  rw [equal,Int.mul_eq_zero]
  unfold speed
  omega

theorem selection (J h : Int) : common J h ∧ creates J h ↔ J = 0 ∧ h ≠ 0 := by
  rw [common_iff]
  change _ ∧ h ≠ 0 ↔ _
  omega

end Cone
