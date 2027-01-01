module

public import Distinctions.Observer.RallyGasCount

@[expose] public section

/-! # Fibonacci counts for the ordinary and exceptional launches -/

namespace Distinctions.Observer.RallyGas.Trail
open Mark State

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

theorem fib_add_two (n) : fib (n+2) = fib n + fib (n+1) := by rw [fib]

def count (n : Nat) (s : Mark) (p : Bool) (i : State) :=
  words n fun w => if accept (scan s p i w) then 1 else 0

theorem count_succ (n s p i) :
    count (n+1) s p i = sum3 (fun x => count n s (!p) (read s p i x)) := by
  simp only [count, words, scan]

/-- The free reader counts path subsets without neighbors. A blocked position
drops one free choice. Requiring the first position to be marked drops two. -/
theorem suffix_counts (n : Nat) (s : Mark) (p : Bool) :
    count n s p free = fib (n+2) ∧ count n s p block = fib (n+1) ∧
    count n s p need = fib n ∧ count n s p dead = 0 := by
  induction n generalizing p with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hf,hb,hn,hd⟩ := ih (!p)
    cases p <;> simp only [count_succ, sum3, read, Bool.not_true, Bool.not_false] at * <;>
      simp [hf,hb,hd, fib_add_two (n+1), Nat.add_assoc]
    omega

/-- The exceptional first choice either leaves a free suffix or requires a mark. -/
theorem prefix_counts (n : Nat) (s : Mark) (p : Bool) :
    count (n+1) s p start =
      if s = b then fib (n+2) + fib n else fib (n+1+2) := by
  obtain ⟨hf,hb,hn,hd⟩ := suffix_counts n s (!p)
  cases p <;> cases s <;> simp only [Bool.not_true, Bool.not_false] at * <;>
    simp [count_succ, sum3, read, hf, hb, hn, hd, fib_add_two (n+1), Nat.add_assoc] <;> omega

def total (s : Mark) (n : Nat) := histories s n fun _ => 1

theorem ordinary (s : Mark) (h : s ≠ b) (n : Nat) :
    total s (n+1) = fib (n+1) := by
  unfold total
  cases n with
  | zero => rw [base_one]; rfl
  | succ n =>
    rw [exact_trails s n (Or.inl h)]
    change count n s (first s n) start = fib (n+2)
    cases n with
    | zero => rfl
    | succ n => rw [prefix_counts, if_neg h]

/-- An additive form of the Lucas count, valid from the two-turn exception
onward. Squaring this identity combines all three low launches. -/
theorem exceptional (n : Nat) : total b (n+2) + fib (n+2) = 3 * fib (n+1) := by
  unfold total
  cases n with
  | zero => rw [base_two]; rfl
  | succ n =>
    rw [exact_trails b (n+1) (Or.inr (Nat.succ_ne_zero n))]
    change count (n+1) b (first b (n+1)) start + _ = _
    rw [prefix_counts, if_pos rfl, fib_add_two (n+1), fib_add_two n]
    omega

end Distinctions.Observer.RallyGas.Trail
