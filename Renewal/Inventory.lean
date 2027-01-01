module

public import Std

@[expose] public section

/- Finite implications on a common integer scale. The entropy and operator
   inequalities themselves are hypotheses, not Lean theorems here. -/
namespace Inventory
def runningSum (jobs : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => runningSum jobs k + jobs k

theorem runningSum_step (jobs : Nat → Nat) (j : Nat) :
   runningSum jobs (j+1) = runningSum jobs j + jobs j := rfl

theorem one_round (c g V U b : Nat)
    (before : g * b + U = V)
    (capacity : (c+g)*b ≤ V) :
    c*V ≤ (c+g)*U := by
  have H := Nat.mul_le_mul_left g capacity
  subst V
  simp only [Nat.mul_add, Nat.add_mul] at *
  have h1 : g * (c*b) = c * (g*b) := by ac_rfl
  omega

theorem iterate (c g : Nat) (V : Nat → Nat)
    (step : ∀ i, c * V i ≤ (c+g)* V (i+1)) (k : Nat) :
    c^k * V 0 ≤ (c+g)^k * V k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = c * (c^k * V 0) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ c * ((c+g)^k * V k) := Nat.mul_le_mul_left _ ih
      _ = (c+g)^k * (c * V k) := by ac_rfl
      _ ≤ (c+g)^k * ((c+g)*V (k+1)) := Nat.mul_le_mul_left _ (step k)
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

theorem finite_horizon (c g : Nat) (V jobs : Nat → Nat)
    (balance : ∀ i, g*jobs i + V (i+1) = V i)
    (room : ∀ i, (c+g)*jobs i ≤ V i) (k : Nat) :
    c^k * V 0 + (c+g)^k*(g*runningSum jobs k) ≤ (c+g)^k * V 0 := by
  have H := iterate c g V (fun i => one_round c g (V i) (V (i+1)) (jobs i)
    (balance i) (room i)) k
  have A : V k + g*runningSum jobs k = V 0 := by
    clear H
    induction k with
    | zero => simp [runningSum]
    | succ k ih =>
      rw [runningSum_step, Nat.mul_add]
      have a := balance k
      omega
  calc
    _ ≤ (c+g)^k * V k + (c+g)^k * (g * runningSum jobs k) := Nat.add_le_add_right H _
    _ = _ := by rw [←Nat.mul_add, A]

theorem capacity_with_correlation (volume entropy reserve cost count : Nat)
    (H : entropy + cost * count ≤ volume + reserve) :
    cost * count ≤ (volume + reserve) - entropy := by omega

theorem no_fresh_reserve (volume entropy cost count : Nat)
    (H : entropy + cost * count ≤ volume) (eq : entropy = volume)
    (pos : 0 < cost) : count = 0 := by
  have h : cost * count = 0 := by omega
  exact (Nat.mul_eq_zero.mp h).resolve_left (Nat.ne_of_gt pos)

theorem back_cone (diameter depth blockLength : Nat)
    (region : diameter ≤ 2 + 2 * depth) (fit : blockLength ≤ diameter) :
    blockLength ≤ 2 + 2 * depth := Nat.le_trans fit region

theorem exact_rank (x rank extra : Nat)
    (positive : 0 < rank) (H : x * rank ≤ extra * rank) : x ≤ extra :=
  Nat.le_of_mul_le_mul_right H positive
end Inventory

