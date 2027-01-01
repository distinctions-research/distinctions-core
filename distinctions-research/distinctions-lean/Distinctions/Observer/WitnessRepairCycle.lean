module

public import Distinctions.Observer.WitnessRepairPrice
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

/-!
# One launch, k quiet visits, one bad predecessor

The same cycle minimizes the total of all prefix losses for every
finite horizon. The integer price is the number of full periods
fitting in the prefix including the starting observation.
-/

namespace Distinctions.Observer.WitnessRepair.Window.Cycle
open Finset

variable (k : ℕ)
abbrev Phase := Fin (k+2)
def flag (x : Phase k) (i : ℕ) : ℕ := if x + (i : Phase k) = 0 then 1 else 0

def path (x : Phase k) : Track where
  mark := flag k x
  bad i := flag k x i + flag k x (i+1)
  binary i := by
    have ne : (1 : Phase k) ≠ 0 := by
      intro e
      have h := congrArg Fin.val e
      change 1 % (k+2) = 0 at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      contradiction
    unfold flag
    by_cases h : x + (i : Phase k) = 0
    · simp [Nat.cast_add, ← add_assoc, h, ne]
    · rw [if_neg h]; split <;> omega
  pair i := le_rfl

def bank : Sample (Phase k) where
  path := path k
  mass _ := 1
  positive _ := le_rfl.trans zero_le_one

theorem shift (x : Phase k) (i j : ℕ) : flag k x (i+j) = flag k (x+i) j := by
  simp [flag, add_assoc]

theorem stationary (n : ℕ) : Steady (bank k) n := by
  intro i j _ g
  apply Fintype.sum_equiv (Equiv.addRight (i : Phase k))
  intro x
  have e (u : ℕ) : (path k x).bad (i+u) = (path k (x+i)).bad u := by
    change flag k x (i+u) + flag k x (i+u+1) = _
    rw [Nat.add_assoc, shift, shift]
    rfl
  have p : loss (path k x) i j = loss (path k (x+i)) 0 j := by
    unfold loss total
    apply sum_congr rfl
    intro t _
    rw [Nat.zero_add, Nat.add_assoc, e]
  have a : (path k x).mark i = (path k (x+i)).mark 0 := shift k x i 0
  simp only [count, bank, Equiv.coe_addRight, good, p, a, e]

theorem marked : starts (bank k) = 1 := by
  simp [starts, count, bank, path, flag]

theorem quiet_slots : space (bank k) = k := by
  have marks (i : ℕ) : (∑ x : Phase k, (flag k x i : ℝ)) = 1 := by
    apply Eq.trans _ (marked k)
    apply Fintype.sum_equiv (Equiv.addRight (i : Phase k))
    intro x
    simp [bank, path, flag]
  have e (x : Phase k) : (good (path k x) 0 : ℝ) =
      1 - (flag k x 0 : ℝ) - (flag k x 1 : ℝ) := by
    rw [good, Nat.cast_sub ((path k x).binary 0)]
    simp only [path, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]
  simp only [space, count, bank, one_mul, e, sum_sub_distrib, marks]
  simp [Phase]
  ring

theorem counted (n : ℕ) : cost (bank k) n = (burden (path k 0) n : ℝ) := by
  have m (x : Phase k) : (path k x).mark 0 = if x = 0 then 1 else 0 := by
    simp [path, flag]
  simp [cost, count, bank, m, ite_mul]

theorem origin (t : ℕ) :
    flag k 0 t = if t % (k+2) = 0 then 1 else 0 := by
  simp [flag, Fin.ext_iff, Fin.val_natCast]

theorem initial (i : ℕ) (hi : i ≤ k) : loss (path k 0) 0 i = 0 := by
  unfold loss total
  apply sum_eq_zero
  intro j hj
  have := mem_range.mp hj
  change flag k 0 (0+j+1) + flag k 0 (0+j+1+1) = 0
  rw [origin, origin, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    if_neg (by omega), if_neg (by omega)]

theorem penultimate : loss (path k 0) 0 (k+1) = 1 := by
  rw [loss, last]
  change loss (path k 0) 0 k + (flag k 0 (0+k+1) + flag k 0 (0+k+1+1)) = 1
  rw [initial k k le_rfl, Nat.zero_add k, origin, origin, Nat.mod_eq_of_lt (by omega),
    Nat.mod_self, if_neg (by omega), if_pos rfl]

theorem full : loss (path k 0) 0 (k+2) = 2 := by
  rw [loss, last]
  change loss (path k 0) 0 (k+1) +
    (flag k 0 (0+(k+1)+1) + flag k 0 (0+(k+1)+1+1)) = 2
  rw [penultimate, Nat.zero_add (k+1), origin, origin, Nat.mod_self,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), if_pos rfl, if_neg (by omega)]

theorem rollover (n : ℕ) : loss (path k 0) 0 (k+2+n) = 2 + loss (path k 0) 0 n := by
  unfold loss total
  rw [sum_range_add]
  refine congrArg₂ Nat.add (full k) (sum_congr rfl ?_)
  intro i _
  have rep (j : ℕ) : flag k 0 (k+2+j) = flag k 0 j := by rw [origin, origin, Nat.add_mod_left]
  simp only [path, Nat.zero_add, Nat.add_assoc (k+2), rep]

theorem small (n : ℕ) (h : n ≤ k) : burden (path k 0) n = 0 := by
  apply sum_eq_zero
  intro j hj
  exact initial k _ (Nat.le_trans (mem_range.mp hj) h)

theorem edge : burden (path k 0) (k+1) = 1 := by
  rw [burden, sum_range_succ, penultimate]
  exact congrArg (· + 1) (small k k le_rfl)

theorem period (n : ℕ) :
    burden (path k 0) (k+2+n) = 3 + 2*n + burden (path k 0) n := by
  have t : burden (path k 0) (k+2) = 3 := by
    rw [burden, sum_range_succ, full]
    exact congrArg (· + 2) (edge k)
  unfold burden at *
  rw [sum_range_add, t]
  simp only [Nat.add_assoc (k+2), rollover, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  omega

theorem exact_price (n q : ℕ) (rounds : (n+1)/(k+2) = q) :
    burden (path k 0) n + q*(2*q-1) + (q+1)*q*k = 2*q*n := by
  induction q generalizing n with
  | zero =>
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < k+2)).mp
      (show (n+1)/(k+2) < 1 by omega)
    simp [small k n (by omega)]
  | succ q ih =>
    by_cases h : k+2 ≤ n
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_assoc (k+2), Nat.add_comm (k+2), Nat.add_div_right _ (by omega)] at rounds
      have e := ih d (by omega)
      rw [period]
      cases q with
      | zero => simp at e; simp [e]; ring
      | succ q =>
        rw [show 2*(q+1)-1 = 2*q+1 by omega] at e
        rw [show 2*(q+1+1)-1 = 2*q+3 by omega]
        linarith only [e]
    · have b : n = k+1 := by
        apply Nat.le_antisymm (by omega)
        apply Nat.le_of_not_lt
        intro hn
        have d := Nat.div_eq_of_lt (by omega : n+1 < k+2)
        omega
      subst n
      rw [Nat.div_self (by omega)] at rounds
      have : q = 0 := by omega
      subst q
      rw [edge]
      simp
      omega

/-- One cycle is optimal simultaneously at every finite horizon, for
the sum of prefix losses conditional on the marked launches. -/
theorem minimum {Ω : Type} [Fintype Ω] (s : Sample Ω) (n : ℕ)
    (steady : Steady s n) (slots : space s = k * starts s) :
    cost (bank k) n * starts s ≤ cost s n := by
  let q := (n+1)/(k+2)
  have e := exact_price k n q rfl
  have same := congrArg (fun j : ℕ => (j:ℝ) * starts s) e
  have lower := price s steady q
  rw [slots] at lower
  rw [counted]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at same
  linarith only [lower,same]

end Distinctions.Observer.WitnessRepair.Window.Cycle
