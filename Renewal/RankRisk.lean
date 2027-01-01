module

public import RankDecision
public import EndpointCost

@[expose] public section

/-!
# How a decision bound becomes a handoff bound

Equalize all denominators, then sort the sites by descending
prediction d. X multiplies d² and Y multiplies (b-d)².
For X use the lowest allowed mass on every prefix. For Y use the
lowest allowed mass on every suffix. Both requirements can be met
by the same pair of opposite geometric laws. Ordering and subset
certificates are explicit, as in RankDecision.
-/
namespace RankRisk
open RankDecision Seed

variable {n : Nat} {X Y U W d : Nat → Int} {b : Int}

def risk (X cost : Nat → Int) (n : Nat) := total (fun i => X i * cost i) n

/-- Summation by parts, with a terminal coefficient t. -/
theorem abel {f : Nat → Int} {t : Int}
    (pref : ∀ k, k ≤ n → total U k ≤ total X k)
    (dec : ∀ i j, i ≤ j → j < n → f j ≤ f i)
    (low : ∀ i, i < n → t ≤ f i) :
    risk U f n + (total X n - total U n)*t ≤ risk X f n := by
  induction n generalizing t with
  | zero => simp [risk,total]
  | succ n ih =>
    have h := ih (t := f n) (fun k hk => pref k (by omega))
      (fun i j a c => dec i j a (by omega)) (fun i hi => dec i n (by omega) (by omega))
    have p := Int.mul_le_mul_of_nonneg_left (low n (by omega))
      (show 0 ≤ total X (n+1) - total U (n+1) by have h0 := pref (n+1) (by omega); omega)
    unfold risk at h ⊢
    rw [total,total,total,total]
    simp only [total,Int.sub_mul,Int.add_mul] at p
    rw [Int.sub_mul] at h
    simp only [Int.sub_mul,Int.add_mul]
    omega

def Cost (X Y d : Nat → Int) (b : Int) (n : Nat) :=
  risk X (fun i => sq (d i)) n + risk Y (fun i => sq (b - d i)) n

theorem risk_neg (f g : Nat → Int) (n : Nat) :
    risk g (fun i => -f i) n = -risk g f n := by
  unfold risk
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,total,Int.mul_neg,ih]; omega

/-- U increases geometrically, W decreases geometrically in the
application. The result only needs the extremal prefix inequalities. -/
theorem simultaneous
    (low : ∀ k, k ≤ n → total U k ≤ total X k)
    (high : ∀ k, k ≤ n → total Y k ≤ total W k)
    (same : total W n = total Y n)
    (bounds : ∀ i, i < n → 0 ≤ d i ∧ d i ≤ b)
    (dec : ∀ i j, i ≤ j → j < n → d j ≤ d i) :
    Cost U W d b n ≤ Cost X Y d b n := by
  have one := abel (f := fun i => sq (d i)) (t := 0) low
    (fun i j a c => Int.mul_self_le_mul_self (bounds _ c).1 (dec i j a c))
    (fun i _ => sq_nn (d i))
  have two := abel (f := fun i => -sq (b - d i)) (t := -sq b) high
    (fun i j a c => Int.neg_le_neg (Int.mul_self_le_mul_self
      (show 0 ≤ b - d i by have p := bounds i (by omega); omega)
      (Int.sub_le_sub_left (dec i j a c) b)))
    (fun i h => Int.neg_le_neg (Int.mul_self_le_mul_self
      (show 0 ≤ b - d i by have p := bounds i h; omega) (by have := (bounds i h).1; omega)))
  rw [same,Int.sub_self,Int.zero_mul,risk_neg,risk_neg] at two
  rw [Int.mul_zero] at one
  unfold Cost
  omega

/-- Obtain the prefix hypothesis for a set of k states. Use the
same lemma for the complement to bound the other law from above. -/
theorem subset {r : Int} {w : Nat → Int} (hr : 1 < r) (law : Ranked r n w)
    (set : Nat → Bool) {k : Nat} (size : card set n = k) (bound : k ≤ n) :
    total (ladder r) k * total w n ≤ errors w set n * total (ladder r) n := by
  have a := rank_error hr law set
  have z := ladder_attains r bound
  rw [(initial_mass _ _ _).2,Nat.min_eq_right bound] at z
  rw [size] at a
  have t0 := (ladder_ranked (n := n) hr (by
    have h := law.mass
    cases n <;> simp [total] at * <;> omega)).mass
  have u := Int.mul_le_mul_of_nonneg_right a (Int.le_of_lt t0)
  rw [Int.mul_assoc,Int.mul_comm (total w n),← Int.mul_assoc,z,
    Int.mul_assoc,Int.mul_assoc] at u
  have nz : n ≠ 0 := by
    intro e
    have p := law.mass
    rw [e,total] at p
    omega
  apply Int.le_of_mul_le_mul_left u
  have t := strict_power hr (by omega : 0 < n)
  rw [Int.pow_zero] at t
  omega

end RankRisk
