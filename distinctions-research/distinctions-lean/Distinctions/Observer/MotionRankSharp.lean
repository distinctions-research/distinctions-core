module

public import Distinctions.Observer.MotionRank

@[expose] public section

/-!
# Exact counts on a periodic guide

Start at an exceptional rank. It recurs every p positions. The
fraction requiring preparation on a full cycle is (p-1)/p.
The period-three example attains the integer lower bound for
all window lengths simultaneously.
-/

noncomputable section
namespace Distinctions.Observer.MotionRank

variable {x y : Stream} {k : ℤ} {p : ℕ}

theorem count_succ (x y : Stream) (k : ℤ) (n : ℕ) :
    count x y k (n+1) = count x y k n + cost x y (k+n) := by
  induction n generalizing k with
  | zero => simp [count]
  | succ n ih =>
    rw [count,ih,show count x y k (n+1) = cost x y k + count x y (k+1) n by rw [count]]
    simp only [Nat.cast_add,Nat.cast_one,
      show k+1+(n:ℤ) = k+((n:ℤ)+1) by omega,Nat.add_assoc]

theorem exact_count (hp : Least x p) (hk : Exempt x y k) (n : ℕ) :
    count x y k (n+1) + n/p = n := by
  induction n with
  | zero => simp [count,cost,hk]
  | succ n ih =>
    have hd : Exempt x y (k + ↑(n+1 : ℕ)) ↔ p ∣ n+1 := by
      rw [periodic hp hk,Int.modEq_iff_dvd,add_comm k,add_sub_cancel_right]
      exact Int.natCast_dvd_natCast
    rw [count_succ x y k (n+1),cost,hd,Nat.succ_div]
    split <;> omega

def upperThird : Stream := fun i => decide (i % 3 = 0)
def lowerThird : Stream := fun i => !upperThird i

theorem stocks : Stock upperThird true ∧ Stock lowerThird false := by
  have hits (i : ℤ) : ∃ j, i ≤ j ∧ j < i+5 ∧ j % 3 = 0 := by
    refine ⟨i+((3-i)%3),by omega,by omega,by omega⟩
  constructor <;> constructor
  all_goals
    first
      | intro i h; simp [lowerThird,upperThird] at h ⊢; omega
      | intro i; simpa [lowerThird,upperThird] using hits i

theorem period_three : Least upperThird 3 := by
  refine ⟨by decide,?_,fun _ h hp => separated stocks.1 hp h⟩
  intro i
  unfold upperThird
  rw [Int.add_emod_right]

theorem origin : Exempt upperThird lowerThird 0 := by
  intro i
  simp [lowerThird,upperThird]
  omega

theorem sharp (n : ℕ) :
    Service upperThird lowerThird (gate upperThird lowerThird) ∧
      count upperThird lowerThird 0 n = 2*n/3 := by
  refine ⟨(operates _ _).mpr ⟨true,stocks⟩,?_⟩
  cases n with
  | zero => rfl
  | succ n =>
    have := exact_count (p := 3) period_three origin n
    omega

end Distinctions.Observer.MotionRank
