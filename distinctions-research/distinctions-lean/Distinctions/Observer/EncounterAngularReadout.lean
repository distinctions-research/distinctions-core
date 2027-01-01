module

public import Distinctions.Observer.EncounterAngularScore
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Two scores identify the two lost weights

For independent arms the assignment error is the mean of the two
weights outside the operating spaces on a compulsory trade. On a
straight passage subtract the product of the weights. Running both
tests with unchanged input ensembles recovers the two weights up to
order. This uses the specific extension fixing the trace-free tensor.
-/

noncomputable section
namespace Distinctions.Observer.EncounterAngular

def Outside (ρ : Density) (p : ℝ) : Prop := tr ρ = 1 ∧ test ρ project = 1 - (p:ℂ)

variable {ρ σ τ υ : Density} {p q r s : ℝ}

theorem response (h : Outside ρ p) (z : ℂ) :
    overlap ρ z = p + z * (1 - (p:ℂ)) := by
  rw [trace_formula,h.1,h.2]
  ring

theorem error (h : Outside ρ p) (k : Outside σ q) (a b d : Bool) :
    wrong ρ σ a b d = (p+q)/2 - if a = b then 0 else p*q := by
  rw [wrong,response h,response k]
  cases a <;> cases b <;> cases d <;>
    simp [target,phase,Complex.mul_re,Complex.mul_im] <;> ring

theorem identify (h : Outside ρ p) (k : Outside σ q) (m : Outside τ r) (n : Outside υ s)
    (a b d : Bool)
    (trade : wrong ρ σ a a d = wrong τ υ a a d)
    (straight : wrong ρ σ b (!b) d = wrong τ υ b (!b) d) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  rw [error h k,error m n,if_pos rfl,if_pos rfl] at trade
  have hn : b ≠ !b := by cases b <;> decide
  rw [error h k,error m n,if_neg hn,if_neg hn] at straight
  have hs : p+q = r+s := by linarith
  have hp : p*q = r*s := by linarith
  have hz : (p-r)*(p-s) = 0 := by
    calc (p-r)*(p-s) = p*p - p*(r+s) + r*s := by ring
         _ = 0 := by rw [← hs,← hp]; ring
  rcases mul_eq_zero.mp hz with hr|hr
  · exact Or.inl ⟨by linarith,by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith⟩

end Distinctions.Observer.EncounterAngular
