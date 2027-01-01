module

public import Distinctions.Core.FiniteMatrixQuantum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# What a two-site replacement tests

Work in bases where each reset writes zero. A and B label the two
possible sites. The trace pairing of a cross matrix M with a product
of two replacement operators gives either a single entry or a sum of
two entries. The two opposite corners never occur.
-/

noncomputable section
namespace Distinctions.Observer.FirstCorner

open Matrix

abbrev Word := Bool × Bool
abbrev Box := Matrix Word Word ℂ

abbrev zz : Word := (false,false)
abbrev zo : Word := (false,true)
abbrev oz : Word := (true,false)
abbrev oo : Word := (true,true)

/-- Reset the first bit to zero on the branch that removed bit i. -/
def A (i : Bool) : Box :=
  of fun x y => if x.1 = false ∧ y.1 = i ∧ x.2 = y.2 then 1 else 0

/-- Reset the second bit to zero on the branch that removed bit i. -/
def B (i : Bool) : Box :=
  of fun x y => if x.2 = false ∧ y.2 = i ∧ x.1 = y.1 then 1 else 0

def probe (M P Q : Box) : ℂ := (M * (Pᴴ * Q)).trace

theorem aa (M : Box) (i j : Bool) :
    probe M (A i) (A j) = M (j,false) (i,false) + M (j,true) (i,true) := by
  cases i <;> cases j <;>
    simp [probe,trace,mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,A,add_comm]

theorem bb (M : Box) (i j : Bool) :
    probe M (B i) (B j) = M (false,j) (false,i) + M (true,j) (true,i) := by
  cases i <;> cases j <;>
    simp [probe,trace,mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,B,add_comm]

theorem ab (M : Box) (i j : Bool) :
    probe M (A i) (B j) = M (false,j) (i,false) := by
  cases i <;> cases j <;>
    simp [probe,trace,mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,A,B]

theorem ba (M : Box) (i j : Bool) :
    probe M (B i) (A j) = M (j,false) (false,i) := by
  cases i <;> cases j <;>
    simp [probe,trace,mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,A,B]

def Probes (M : Box) (r : ℝ) : Prop :=
  ∀ i j, ‖probe M (A i) (A j)‖ ≤ r ∧ ‖probe M (B i) (B j)‖ ≤ r ∧
    ‖probe M (A i) (B j)‖ ≤ r ∧ ‖probe M (B i) (A j)‖ ≤ r

theorem entries (M : Box) (r : ℝ) : Probes M r ↔
    ∀ i j, ‖M (j,false) (i,false) + M (j,true) (i,true)‖ ≤ r ∧
      ‖M (false,j) (false,i) + M (true,j) (true,i)‖ ≤ r ∧
      ‖M (false,j) (i,false)‖ ≤ r ∧ ‖M (j,false) (false,i)‖ ≤ r := by
  simp only [Probes,aa,bb,ab,ba]

theorem diagonal (M : Box) :
    M oo oo = probe M (A true) (A true) - probe M (B false) (B false) +
      probe M (A false) (B false) := by
  rw [aa,bb,ab]
  unfold oo
  ring

end Distinctions.Observer.FirstCorner
