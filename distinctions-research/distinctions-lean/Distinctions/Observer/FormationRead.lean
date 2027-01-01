module

public import Distinctions.Observer.SeparatedRead
public import Distinctions.Observer.FormationExchange

@[expose] public section

/-!
# A sharp restriction on separated evidence of formation

With equal incident flux the total effect in the selected outgoing
modes is the identity. For any reported outcome E the relative weight
of a single parent is tr(E F) / tr(E). Turning over the second system
makes both swaps in the expression for F positive rank-one forms.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange

open Matrix SeparatedRead
open scoped ComplexOrder Kronecker

def diagonalPair (i : Index) : ℂ := if i.1 = i.2 then 1 else 0

def reversePair (i : Index) : ℂ := if i.1 = i.2.swap then 1 else 0

theorem turn_swap (i j : Index) :
    pt W i j = diagonalPair i * star (diagonalPair j) := by
  change W (i.1,j.2) (j.1,i.2) = _
  rw [W_entry]
  by_cases h : i.1 = i.2 <;> by_cases g : j.1 = j.2 <;>
    simp [diagonalPair,h,g,eq_comm (a := j.2) (b := j.1)]

theorem turn_cross (i j : Index) :
    pt (A*B*W) i j = reversePair i * star (reversePair j) := by
  change (A*B*W) (i.1,j.2) (j.1,i.2) = _
  rw [cross_entry]
  have e : j.2 = j.1.swap ↔ j.1 = j.2.swap := by
    constructor <;> intro h <;> simp [h]
  by_cases h : i.1 = i.2.swap <;> by_cases g : j.1 = j.2.swap <;>
    simp [reversePair,h,g,e]

def mass (E : Op) := E.trace.re
def singleMass (E : Op) := (E * F).trace.re
def posterior (E : Op) := singleMass E / mass E

theorem accounting (E : Op) :
    4 * singleMass E + (E*W).trace.re + (E*(A*B*W)).trace.re = 2 * mass E := by
  rw [singleMass,mass,paired,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.mul_add,trace_sub,trace_smul,trace_smul,trace_add]
  norm_num [smul_eq_mul,Complex.mul_re,Complex.inv_re,Complex.inv_im,Complex.normSq_apply]
  ring

theorem ppt (E : Op) (h : (pt E).PosSemidef) : 2 * singleMass E ≤ mass E := by
  have h₀ := nonnegative h diagonalPair turn_swap
  have h₁ := nonnegative h reversePair turn_cross
  linarith [accounting E]

theorem ceiling {E : Op} (h : Separated E) (hu : 0 < mass E) :
    posterior E ≤ 1/2 := by
  rw [posterior,div_le_iff₀ hu]
  linarith [ppt E h.positive.2]

theorem equality_iff (E : Op) (h : (pt E).PosSemidef) (hu : 0 < mass E) :
    posterior E = 1/2 ↔ (E*W).trace.re = 0 ∧ (E*(A*B*W)).trace.re = 0 := by
  have h₀ := nonnegative h diagonalPair turn_swap
  have h₁ := nonnegative h reversePair turn_cross
  rw [posterior,div_eq_iff hu.ne']
  constructor
  · intro he
    constructor <;> linarith [accounting E]
  · rintro ⟨h₁,h₂⟩
    linarith [accounting E]

end Distinctions.Observer.FormationExchange
