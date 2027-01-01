module

public import OrbitSign

@[expose] public section
namespace OrbitSign
open Seed
def loss (m k : Int) (i : Nat) : Int :=
  if side m i = side m (i+k) then 0 else 1

def mark (a i : Nat) : Int := if i < a then 1 else 0

theorem prefix_count (a n : Nat) : total (mark a) n = (min a n : Nat) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,mark]; split <;> omega

theorem sum4 (a b c d : Nat) (n : Nat) :
    total (fun i => mark a i-mark b i+mark c i-mark d i) n =
    total (mark a) n-total (mark b) n+total (mark c) n-total (mark d) n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih]; omega

theorem equal_on {n : Nat} (f g : Nat → Int) (h : ∀ i, i<n → f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,h n (by omega),ih (fun i a => h i (by omega))]

theorem near {m : Nat} (i : Int) (a : 0 ≤ i) (b : i < 2*(m:Int)) :
    side m i = if i < (m:Int) then 1 else -1 := by
  rw [side,Int.emod_eq_of_lt a b]

theorem positive_windows {m k : Nat} (le : k ≤ m) (i : Nat) (live : i < 2*m) :
    loss m k i = mark m i-mark (m-k) i+mark (2*m) i-mark (2*m-k) i := by
  unfold loss mark
  rw [near _ (by omega) (by omega)]
  by_cases z : (i:Int)+k < 2*m
  · rw [near _ (by omega) z]
    repeat' first | omega | split
  · have t : side m ((i:Int)+k) = side m ((i:Int)+k-2*m) := by
      simpa only [Int.sub_add_cancel] using wrap (m:Int) ((i:Int)+k-2*m)
    rw [t,near _ (by omega) (by omega)]
    repeat' first | omega | split

theorem negative_windows {m k : Nat} (le : k ≤ m) (i : Nat) (live : i < 2*m) :
    loss m (-(k:Int)) i = mark k i-mark 0 i+mark (m+k) i-mark m i := by
  unfold loss mark
  rw [near _ (by omega) (by omega)]
  by_cases z : 0 ≤ (i:Int)+ -(k:Int)
  · rw [near _ z (by omega)]
    repeat' first | omega | split
  · rw [← wrap (m:Int) ((i:Int)+ -(k:Int)),near _ (by omega) (by omega)]
    repeat' first | omega | split

theorem folded_loss {m k : Nat} (le : k ≤ m) :
    total (loss m k) (2*m) = 2*(k:Int) ∧
    total (loss m (-(k:Int))) (2*m) = 2*(k:Int) := by
  rw [equal_on _ _ (positive_windows le),equal_on _ _ (negative_windows le),sum4,sum4]
  simp only [prefix_count]
  omega

end OrbitSign
