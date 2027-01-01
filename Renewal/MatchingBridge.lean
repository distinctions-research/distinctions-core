import R67Chain
import FinalChain
import CompletionGate

/-!
# One physical table for the two constructions

The natural-number deck omits the hole. Slot zero in the signed table
records precisely that missing receiver. No relabeling is needed.
-/
namespace MatchingBridge

variable {n k l i : Nat}

theorem digits (hn : 3 ≤ n) (k : Nat) :
    Vacancy.state n k =
    Vacancy.board n (k / (n - 1) : Nat) (k % (n - 1) : Nat) := by
  unfold Vacancy.state
  rw [Int.ofNat_ediv, Int.ofNat_emod, Int.ofNat_sub (by omega : 1 ≤ n)]
  rfl

theorem same (hn : 3 ≤ n) (k : Nat) (hi : 0 < i) (lt : i < n) :
    Vacancy.state n k i = ↑(R67.matchAt n k i) := by
  rw [digits hn, Vacancy.simple ⟨by omega, by omega⟩]
  unfold R67.matchAt R67.matching Vacancy.height
  rw [if_neg (by omega : (i : Int) ≠ 0)]
  by_cases p : i + k % (n-1) ≥ n
  · rw [if_pos p, if_pos (show (n:Int)-↑(k%(n-1)) ≤ ↑i by omega)]
    simp only [Int.ofNat_emod, Int.natCast_add, Int.natCast_one]
    congr 1
    omega
  · rw [if_neg p, if_neg (show ¬ (n:Int)-↑(k%(n-1)) ≤ ↑i by omega)]
    simp only [Int.ofNat_emod, Int.natCast_add, Int.natCast_zero]
    congr 1
    omega

theorem hole (hn : 3 ≤ n) (k : Nat) :
    Vacancy.state n k 0 = ↑(R67.holeAt n k) := by
  rw [digits hn, Vacancy.simple ⟨by omega, by omega⟩]
  unfold R67.holeAt R67.vacancy Vacancy.height
  have r := Nat.mod_lt k (by omega : 0 < n-1)
  have le : k%(n-1) ≤ k/(n-1) + n := Nat.le_trans (by omega : k%(n-1) ≤ n) (Nat.le_add_left _ _)
  rw [if_pos rfl]
  conv =>
    rhs
    rw [Int.ofNat_emod, Int.ofNat_sub le, Int.natCast_add]
  congr 1
  omega

theorem lift (n : Nat) (o b u v : Int) :
    Vacancy.lift n o b u v = R67.chart n o b u v := rfl

theorem handoff (hn : 3 ≤ n) (four : (4:Int) ∣ (n:Int))
    (observed : Receiver.completed n k l) (hi : 0 < i) (lt : i < n) :
    R67.matchAt n k i ≠ R67.matchAt n l i := by
  have h := Receiver.sound (by omega : (3:Int) ≤ n) four observed i (by omega) (by omega)
  rw [same hn k hi lt, same hn l hi lt] at h
  exact fun e => h (congrArg Int.ofNat e)

/-- Squared contribution of the uniform transfer estimate at two sweeps.
    This limits the estimate, never the lifetime of the physical job. -/
theorem two_sweep_estimate {w : Nat} (hw : 0 < w) (h : w ≤ n-1) :
    w < 8*(n-1)*w ∧ 8*(n-1)*w ≤ 8*(n-1)*(n-1) :=
  ⟨by simpa using Nat.mul_lt_mul_of_pos_right (by omega : 1 < 8*(n-1)) hw,
   Nat.mul_le_mul_left _ h⟩

end MatchingBridge
