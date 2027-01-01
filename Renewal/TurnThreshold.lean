module

public import TurnCost

@[expose] public section
namespace TurnWait

theorem growth (m : Nat) (a : 20 ≤ m) : 3486784401 ≤ (3:Int)^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : m = 19
    · subst m; decide +kernel
    · rw [Int.pow_succ]; have := ih (by omega); omega

theorem short (m : Nat) (a : 0 < m) (b : m < 20) :
    154472 * denB m < 10^9 * B m 0 := by
  have all : ∀ i : Fin 20, 0 < i.val → 154472 * denB i.val < 10^9 * B i.val 0 := by
    decide +kernel
  exact all ⟨m,b⟩ a

theorem comparison_num (t j : Int) :
    10^9 * (39*(t-1)*(t+1)-24*j*t) - 154472 * (32*(t+1)*(t+1)*j) =
      (39000000000-4943104*j)*((t+1)*(t+1)) -
      78000000000*(t+1)-24000000000*(j*t) := by
  renewal_poly

theorem insufficient (m : Nat) (a : 0 < m) (b : m ≤ 7889) :
    154472 * denB m < 10^9 * B m 0 := by
  by_cases w : m < 20
  · exact short m a w
  let t := (3:Int)^m
  have x : 3486784401 ≤ t := growth m (by omega)
  have p : 0 ≤ t+1 := by omega
  have p2 : 3486784401*(t+1) ≤ (t+1)*(t+1) :=
    Int.mul_le_mul_of_nonneg_right (by omega) p
  have y := Int.mul_le_mul_of_nonneg_right
    (show (m:Int) ≤ 7889 by omega) (show 0 ≤ t by omega)
  have z := Int.mul_le_mul_of_nonneg_right
    (show 3852544 ≤ 39000000000-4943104*(m:Int) by omega) (Int.mul_nonneg p p)
  rw [(initial m).2,denB]
  have id := comparison_num t m
  change 154472 * (32*(t+1)*(t+1)*m) < 10^9 * (39*(t-1)*(t+1)-24*m*t)
  omega

theorem sufficient (m : Nat) (a : 7890 ≤ m) :
    10^9 * B m 0 < 154472 * denB m := by
  let t := (3:Int)^m
  have h : 3486784401 ≤ t := growth m (by omega)
  have p : 0 ≤ t+1 := by omega
  have y := Int.mul_nonneg (show 0 ≤ (m:Int) by omega) (show 0 ≤ t by omega)
  have z := Int.mul_nonpos_of_nonpos_of_nonneg
    (show 39000000000-4943104*(m:Int) ≤ 0 by omega) (Int.mul_nonneg p p)
  rw [(initial m).2,denB]
  have id := comparison_num t m
  change 10^9 * (39*(t-1)*(t+1)-24*m*t) < 154472 * (32*(t+1)*(t+1)*m)
  omega

theorem cutoff (m : Nat) (pos : 0 < m) :
    10^9 * B m 0 < 154472 * denB m ↔ 7890 ≤ m := by
  constructor
  · intro h
    by_cases p : 7890 ≤ m
    · exact p
    · have := insufficient m pos (by omega); omega
  · exact sufficient m

end TurnWait
