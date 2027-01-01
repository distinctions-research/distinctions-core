module

public import Distinctions.Observer.EncounterEntropyBalance

@[expose] public section

/-!
# Reservoir energy at a fixed Hamiltonian

The initial marginal has Gibbs form with log partition constant c.
The conditional entropy of the controller is retained on both cuts.
The comparison takes the outgoing information floor as a premise.
-/

noncomputable section
namespace Distinctions.Observer.EncounterEntropy

open Real

variable {X Y : Type*} [Fintype X] [Fintype Y]

def mean (E p : X → ℝ) := ∑ x, p x * E x

theorem gibbs (E q r : X → ℝ) (β c : ℝ) (hq : ∀ x, q x = exp (-β * E x - c))
    (hqn : ∑ x, q x = 1) (hrn : ∑ x, r x = 1) :
    β * (mean E r - mean E q) = entropy r - entropy q + divergence r q := by
  have hpos : ∀ x, 0 < q x := by intro x; rw [hq]; exact exp_pos _
  have hh (p : X → ℝ) (hp : ∑ x, p x = 1) :
      divergence p q = -entropy p + β * mean E p + c := by
    rw [cross p q hpos]
    have hsum : (∑ x, p x * log (q x)) = -β * mean E p - c := by
      calc
        _ = ∑ x, (-β * (p x * E x) - p x * c) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hq,Real.log_exp]
          ring
        _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
          hp,one_mul,mean]
    rw [hsum]
    ring
  have hd : divergence q q = 0 := by
    unfold divergence
    apply Finset.sum_eq_zero
    intro x _
    rw [div_self (hpos x).ne',Real.log_one,mul_zero]
  linarith [hh q hqn,hh r hrn]

variable {G B : Type*} [Fintype G] [Fintype B]

def reservoir (p : X → G × B → ℝ) (g : G) := ∑ b, matter p (g,b)
def controller (p : X → G × B → ℝ) := entropy (matter p) - entropy (reservoir p)

theorem reservoir_norm (p : X → G × B → ℝ) (hp : ∑ x, source p x = 1) :
    ∑ g, reservoir p g = 1 := by
  unfold reservoir matter
  rw [← Fintype.sum_prod_type (fun gb : G × B => ∑ x, p x gb),Finset.sum_comm]
  exact hp

variable [Nonempty X] (σ : Equiv.Perm X) (τ : X → Equiv.Perm (G × B))
  (p : X → G × B → ℝ) (E : G → ℝ) (β c : ℝ)

theorem energy_balance (hp : ∑ x, source p x = 1)
    (hg : ∀ g, reservoir p g = exp (-β * E g - c)) :
    β * (mean E (reservoir (move σ τ p)) - mean E (reservoir p)) =
      charge (move σ τ p) - charge p + controller p - controller (move σ τ p)
        + divergence (reservoir (move σ τ p)) (reservoir p) := by
  rw [gibbs E _ _ β c hg (reservoir_norm p hp) (reservoir_norm _ (normalized σ τ p hp)),
    ← balance σ τ p hp]
  unfold controller
  ring

theorem comparison (hp : ∑ x, source p x = 1)
    (hg : ∀ g, reservoir p g = exp (-β * E g - c)) {L K : ℝ}
    (floor_out : L ≤ charge (move σ τ p)) (allowance : controller (move σ τ p) ≤ K) :
    L - charge p + controller p - K + divergence (reservoir (move σ τ p)) (reservoir p) ≤
      β * (mean E (reservoir (move σ τ p)) - mean E (reservoir p)) := by
  rw [energy_balance σ τ p E β c hp hg]
  linarith

end Distinctions.Observer.EncounterEntropy
