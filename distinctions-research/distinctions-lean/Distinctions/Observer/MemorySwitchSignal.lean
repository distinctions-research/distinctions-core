module

public import Distinctions.Observer.MemorySwitchCluster
public import Distinctions.Observer.MemorySwitchReadout

@[expose] public section

/-!
# From the delivered letters to the open network

Pick one switch as a reference and one edge as a probe. The signed
reading uses the two answers on the probe, each compared with the
reference switch. The count below includes every microscopic choice
on the network. It gives the mean of the two connection probabilities
times a single contact calibration after dividing by twice the mass.
-/

noncomputable section
namespace Distinctions.Observer.MemorySwitch
open Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (l r : E → V) (n k : ℕ)

/-- Number of microscopic edge choices under a given set of switches. -/
def multiplicity (s : V → Bool) :=
  ∏ e, Fintype.card (Contact n k (s (l e)) (s (r e)))

omit [Fintype V] in
theorem resolve (s : V → Bool) :
    multiplicity l r n k s = ∑ F, weight l r F n k s := by
  unfold weight multiplicity
  rw [← Fintype.prod_sum (fun e f =>
    Fintype.card (Fiber n k (s (l e)) (s (r e)) f))]
  apply prod_congr rfl
  intro e _
  rw [Fintype.sum_bool,fiber_size,fiber_size,contact_count]
  simp only [ite_true,Bool.false_eq_true,ite_false,add_comm]

def connectedMass (u v : V) : ℤ :=
  ∑ F, if component l r F u = component l r F v then
    ∑ s, (weight l r F n k s : ℤ) else 0

theorem correlation (u v : V) :
    ∑ s, (multiplicity l r n k s : ℤ) * (sign (s u)*sign (s v)) =
      connectedMass l r n k u v := by
  simp only [resolve,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro F _
  rw [← connection l r F]
  apply sum_congr rfl
  intro s _
  cases s u <;> cases s v <;> simp [sign]

def reading (precise : Bool) (u : V) (j : E) : ℤ :=
  ∑ s : V → Bool, sign (s u) *
    (∏ e ∈ univ.erase j, (Fintype.card (Contact n k (s (l e)) (s (r e))) : ℤ)) *
    ∑ x : Contact n k (s (l j)) (s (r j)),
      (measure precise (delivered x).1 + measure precise (delivered x).2)

/-- No boundary condition or symmetry of the graph is required. -/
theorem signal (precise : Bool) (u : V) (j : E) :
    ((base n k : ℤ) + gain n k) * reading l r n k precise u j =
      (calibration n k : ℤ) * (connectedMass l r n k u (l j) +
        connectedMass l r n k u (r j)) := by
  rw [← correlation,← correlation,← sum_add_distrib,reading,mul_sum,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [response,multiplicity,Nat.cast_prod,
    ← mul_prod_erase univ (fun e => (Fintype.card (Contact n k (s (l e)) (s (r e))) : ℤ))
      (mem_univ j),contact_count]
  generalize sign (s u) = w
  cases s (l j) <;> cases s (r j) <;>
    simp only [sign,ite_true,Bool.false_eq_true,Bool.true_eq_false,ite_false,
      Nat.cast_add,Nat.cast_zero] <;> ring

end Distinctions.Observer.MemorySwitch
