module

public import Distinctions.Observer.ReturnEchoPressure

@[expose] public section

/-!
# The cost of a periodic export pattern

With L cuts to wait and c spare slots, keep the first c jobs of each
period and export the rest. The price function rises by zero or one per
arrival and gains exactly L − c over a whole period, wherever it begins.
These two facts control every interval, including partial periods.
-/

namespace Distinctions.Observer.ReturnEcho

/-- Cumulative exports after n duties have ended. L = 0 is immediate clearing. -/
def pattern (L c n : ℕ) : ℕ :=
  if L = 0 then 0 else (n / L) * (L - c) + (n % L - c)

variable {L : ℕ} (c : ℕ)

theorem fragment (q h : ℕ) (hh : h < L) :
    pattern L c (L*q+h) = q * (L - c) + (h - c) := by
  have pos : 0 < L := by omega
  rw [pattern, if_neg (by omega), Nat.mul_add_div pos, Nat.mul_add_mod,
    Nat.div_eq_of_lt hh, Nat.mod_eq_of_lt hh, Nat.add_zero]

theorem period (L n : ℕ) : pattern L c (n+L) = pattern L c n + (L-c) := by
  by_cases h : L = 0
  · simp [h]
  have pos : 0 < L := by omega
  have hd : (n + L) / L = n / L + 1 := by
    simpa using Nat.add_mul_div_left n 1 pos
  have hm : (n + L) % L = n % L := by
    simp
  unfold pattern
  rw [if_neg h,if_neg h,hd,hm,Nat.succ_mul]
  omega

theorem unit_step (L n : ℕ) :
    pattern L c n ≤ pattern L c (n+1) ∧
    pattern L c (n+1) ≤ pattern L c n + 1 := by
  by_cases h : L = 0
  · simp [h,pattern]
  have pos : 0 < L := by omega
  obtain ⟨q,k,hk,rfl⟩ : ∃ q k, k < L ∧ n = L*q+k :=
    ⟨n/L,n%L,Nat.mod_lt _ pos,(Nat.div_add_mod _ _).symm⟩
  rw [fragment c q k hk, Nat.add_assoc]
  by_cases hnext : k+1 < L
  · rw [fragment c q _ hnext]
    omega
  · have eq : L*q+(k+1) = L*(q+1)+0 := by rw [Nat.mul_succ]; omega
    rw [eq, fragment c (q+1) 0 pos, Nat.succ_mul]
    omega

theorem growing (L : ℕ) : Monotone (pattern L c) :=
  monotone_nat_of_le_succ fun n => (unit_step c L n).1

theorem lipschitz (L : ℕ) {a b : ℕ} (hab : a ≤ b) :
    pattern L c b + a ≤ pattern L c a + b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have := (unit_step c L b).2
    change pattern L c (b+1) + a ≤ _
    omega

theorem interval (L : ℕ) {a b : ℕ} (hab : a ≤ b) :
    min (b-a) L + pattern L c a ≤ c + pattern L c b := by
  have whole := period c L a
  by_cases h : b ≤ a+L
  · have part := lipschitz c L h
    omega
  · have next := growing c L (show a+L ≤ b by omega)
    omega

/-- Exact finite error bound for the rate (L − c) / L. The discrepancy
from the linear trend is less than one period, independently of n. -/
theorem rate (pos : 0 < L) (n : ℕ) :
    pattern L c n * L ≤ n * (L-c) ∧
    n * (L-c) < pattern L c n * L + L*L := by
  obtain ⟨q,k,hk,rfl⟩ : ∃ q k, k < L ∧ n = L*q+k :=
    ⟨n/L,n%L,Nat.mod_lt _ pos,(Nat.div_add_mod _ _).symm⟩
  rw [fragment c q k hk, Nat.add_mul, Nat.add_mul]
  have eq : q * (L-c) * L = L*q*(L-c) := by ac_rfl
  rw [eq]
  have low : (k-c)*L ≤ k*(L-c) := by
    rw [Nat.sub_mul,Nat.mul_sub]
    have : k*c ≤ c*L := by
      rw [Nat.mul_comm c]
      exact Nat.mul_le_mul_right c hk.le
    omega
  have high : k*(L-c) < L*L :=
    lt_of_le_of_lt (Nat.mul_le_mul_left k (Nat.sub_le L c))
      (Nat.mul_lt_mul_of_pos_right hk pos)
  omega

end Distinctions.Observer.ReturnEcho
