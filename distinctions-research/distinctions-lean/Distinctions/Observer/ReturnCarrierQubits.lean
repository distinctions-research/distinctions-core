module

public import Distinctions.Observer.ReturnCarrierPhase
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# All three occupied qubits

A state assigns an amplitude to each of eight words. Every gate below acts
on the whole state, including the vacuum and the two-excitation sector.
The function space norm serves only to define the operator exponential.
-/

noncomputable section
namespace Distinctions.Observer.ReturnCarrier
open Complex Real

abbrev Word := Bool × Bool × Bool
abbrev State := Word → ℂ
abbrev Gate := State →L[ℂ] State

def rewire (f : Word → Word) : Gate where
  toFun v w := v (f w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun w => continuous_apply (f w)

def A := rewire fun w => (w.2.1, w.1, w.2.2)
def B := rewire fun w => (w.1, w.2.2, w.2.1)
def C := rewire fun w => (w.2.2, w.2.1, w.1)
def K : Gate := A + B + C

theorem swap_twice : A * A = 1 := by
  ext v w
  rfl

/-- Among three bits two coincide. Hence a transposition of any word
leaves the multiset of its three swapped words unchanged. -/
theorem symmetrize (v : State) (a b c : Bool) :
    K v (a,b,c) = v (a,b,c) + v (c,a,b) + v (b,c,a) := by
  change v (b,a,c) + v (a,c,b) + v (c,b,a) = _
  cases a <;> cases b <;> cases c <;> abel

theorem central_right : K * A = K ∧ K * B = K ∧ K * C = K := by
  refine ⟨?_, ?_, ?_⟩ <;> ext v ⟨a,b,c⟩ <;>
    rw [ContinuousLinearMap.mul_apply, symmetrize v a b c]
  · change v (a,b,c) + v (c,a,b) + v (b,c,a) = _
    rfl
  · change v (b,c,a) + v (a,b,c) + v (c,a,b) = _
    abel
  · change v (c,a,b) + v (b,c,a) + v (a,b,c) = _
    abel

theorem central_left : A * K = K ∧ B * K = K ∧ C * K = K := by
  refine ⟨?_, ?_, ?_⟩ <;> ext v ⟨a,b,c⟩ <;>
    rw [ContinuousLinearMap.mul_apply, symmetrize v a b c]
  · change v (a,b,c) + v (b,c,a) + v (c,a,b) = _
    abel
  · change v (c,a,b) + v (a,b,c) + v (b,c,a) = _
    abel
  · change v (b,c,a) + v (c,a,b) + v (a,b,c) = _
    abel

theorem withA : Commute K A := central_right.1.trans central_left.1.symm
theorem withB : Commute K B := central_right.2.1.trans central_left.2.1.symm
theorem withC : Commute K C := central_right.2.2.trans central_left.2.2.symm

theorem three_times : K * K = (3 : ℂ) • K := by
  obtain ⟨a,b,c⟩ := central_right
  calc
    K * K = K * (A+B+C) := rfl
    _ = _ := by rw [mul_add, mul_add, a, b, c]; module

theorem period : pulse K (2 * π / 3) = 1 :=
  central_period three_times

theorem quarter : pulse A (π / 2) = (-I) • A :=
  swap_pulse swap_twice

/-- Accumulated pair angles, in the order 12, 23, 13. -/
def angles (a b c : ℝ) : Gate := (a : ℂ) • A + (b : ℂ) • B + (c : ℂ) • C

theorem resolve {H G : Gate} (h : Commute H G) (s t : ℝ) :
    pulse ((s : ℂ) • H + (t : ℂ) • G) 1 = pulse H s * pulse G t := by
  unfold pulse
  rw [← NormedSpace.exp_add_of_commute ((h.smul_left _).smul_right _)]
  congr 1
  push_cast
  module

theorem matched (s t : ℝ) :
    pulse (angles s t t) 1 = pulse K t * pulse A (s - t) := by
  rw [← resolve withA, angles, K, ofReal_sub]
  congr 1
  module

end Distinctions.Observer.ReturnCarrier
