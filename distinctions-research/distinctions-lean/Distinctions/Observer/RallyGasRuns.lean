module

public import Distinctions.Observer.RallyGasFib

@[expose] public section

/-!
# Counting consecutive returns

An episode grows two trails one row at a time. A success requires reflection
at both outer corners and passage through the new center. The opening gate
has four equiprobable low inputs. Each further level has nine exterior pairs.
-/

namespace Distinctions.Observer.RallyGas.Trail
open Mark

abbrev Row := List Mark × Mark × Bool

/-- At the diagonal the two outputs of the corner gates meet. On the second
side we use the mirror convention, allowed by `legalBest.mirror`. -/
def meet (f : List Mark → List Mark → Nat) (r q : Row) :=
  let c := best (r.2.1, q.2.1)
  if r.2.2 && q.2.2 && !(reflection r.2.1 q.2.1)
  then f (r.1 ++ [c.1]) (q.1 ++ [c.2])
  else 0

def runs : Nat → List Mark → List Mark → Nat
  | 0, _, _ => 1
  | n+1, w, v => sum3 fun x => sum3 fun y => meet (runs n) (cross w x) (cross v y)

def episodes (n : Nat) := eligible best fun p => runs n [p.1] [p.2]

/-- The same constrained side count as `histories`, evaluated from the future. -/
def cost (s : Mark) : Nat → List Mark → Nat
  | 0, _ => 1
  | n+1, w => nextRow s (cost s n) w

theorem cost_initial (s : Mark) (n) : cost s n [s] = total s n := by
  have aux (m k) : histories s m (cost s k) = cost s (m+k) [s] := by
    induction m generalizing k with
    | zero => simp [histories]
    | succ m ih =>
      rw [histories, Nat.succ_add]
      exact ih (k+1)
  exact (aux n 0).symm

theorem cost_low (s) (hs : s ≠ t) (n) : cost s n = cost a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext w
    simp only [cost, ih, nextRow, step, center, goal, if_neg hs, if_neg (show a ≠ t by decide)]

theorem cross_snoc (w : List Mark) (x z) :
    cross (w ++ [x]) z =
      let r := roll w z
      let d := best (x,r.2)
      (r.1 ++ [d.1], d.2, reflection x r.2) := by
  induction w generalizing z with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.cons_append, roll]
    have h := ih (best (y,z)).2
    cases he : ys ++ [x] with
    | nil => simp at he
    | cons =>
      rw [he] at h
      simp only [cross, h, List.cons_append]

theorem roll_snoc (w : List Mark) (x z) :
    (roll (w ++ [x]) z).2 = (best (x,(roll w z).2)).2 := by
  induction w generalizing z with
  | nil => rfl
  | cons y ys ih => exact ih (best (y,z)).2

theorem low_turn (w : List Mark) (x z) (hx : x ≠ t)
    (h : (cross (w ++ [x]) z).2.2 = true) :
    (cross (w ++ [x]) z).2.1 = t := by
  simp only [cross_snoc] at h ⊢
  cases x <;> cases e : (roll w z).2 <;> simp_all [best, reflection, wall]

theorem high_turn (w : List Mark) (z) (h : (cross (w ++ [t]) z).2.2 = true) :
    (cross (w ++ [t]) z).2.1 ≠ t ∧
    (cross (w ++ [t]) z).1 = (roll w z).1 ++ [t] := by
  simp only [cross_snoc] at h ⊢
  cases e : (roll w z).2 <;> simp_all [best, reflection, wall]

/-- Any trit leaving a 2 is low. Thus the next corner turns exactly when
the center appended a 2. -/
theorem forced (w : List Mark) (x z) :
    (cross (w ++ [t] ++ [x]) z).2.2 = decide (x = t) := by
  simp only [cross_snoc, roll_snoc]
  cases x <;> cases (roll w z).2 <;> rfl

theorem split_sum (f g : Mark → Nat) :
    (sum3 fun x => sum3 fun y => f x * g y) = sum3 f * sum3 g := by
  simp only [sum3]
  ring

theorem low_runs (n) (w v : List Mark) (i j : Mark) (hi : i ≠ t) (hj : j ≠ t) :
    runs n (w ++ [i]) (v ++ [j]) = cost a n (w ++ [i]) * cost a n (v ++ [j]) := by
  induction n generalizing w v i j with
  | zero => rfl
  | succ n ih =>
    rw [runs, cost, cost, nextRow, nextRow, ← split_sum]
    apply congrArg sum3
    funext x
    apply congrArg sum3
    funext y
    by_cases hx : (cross (w ++ [i]) x).2.2 = true
    · by_cases hy : (cross (v ++ [j]) y).2.2 = true
      · have h := low_turn w i x hi hx
        have k := low_turn v j y hj hy
        simp only [meet, step, hx, hy, h, k, goal, center]
        exact ih _ _ a a (by decide) (by decide)
      · simp [meet, step, hy]
    · simp [meet, step, hx]

theorem blocked (n) (w v : List Mark) (i j : Mark) (hi : i ≠ t) :
    runs (n+1) (w ++ [t] ++ [i]) (v ++ [t] ++ [j]) = 0 := by
  rw [runs]
  simp only [sum3, meet, forced, decide_eq_false hi, Bool.false_and, Bool.false_eq_true, if_false, Nat.add_zero]

theorem final_turn (w v : List Mark) :
    runs 1 (w ++ [t] ++ [t]) (v ++ [t] ++ [t]) = 9 := by
  have pair (x y) :
      meet (runs 0) (cross (w ++ [t] ++ [t]) x) (cross (v ++ [t] ++ [t]) y) = 1 := by
    have hx := forced w t x
    have hy := forced v t y
    have a1 := (high_turn _ x hx).1
    have a2 := (high_turn _ y hy).1
    have low : ∀ i j : Mark, i ≠ t → j ≠ t → reflection i j = false := by decide
    simp only [meet, hx, hy, low _ _ a1 a2]
    rfl
  rw [runs]
  simp only [sum3, pair]

theorem nine_sum (f g : Mark → Nat) :
    (sum3 fun x => sum3 fun y => 9 * f x * g y) = 9 * sum3 f * sum3 g := by
  simp only [sum3]
  ring

/-- To survive for at least one more turn after the current one, two low
carries must both be 0. In every other case the high marks they leave
behind forbid a reflection at the next corner. -/
theorem continue_high (n : Nat)
    (ih : ∀ w v, runs (n+1) (w ++ [t] ++ [t]) (v ++ [t] ++ [t]) =
      9 * cost t n (w ++ [t] ++ [t]) * cost t n (v ++ [t] ++ [t]))
    (w v : List Mark) (i j : Mark) (hi : i ≠ t) (hj : j ≠ t) :
    meet (runs (n+1)) (w ++ [t], i, true) (v ++ [t], j, true) =
      9 * (if i == a then cost t n (w ++ [t] ++ [t]) else 0) *
        (if j == a then cost t n (v ++ [t] ++ [t]) else 0) := by
  cases i <;> cases j <;> simp_all [meet, best, reflection, wall]
  · simpa using blocked n w v b a (by decide)
  · simpa using blocked n w v a b (by decide)
  · simpa using blocked n w v b b (by decide)

theorem high_step (n : Nat)
    (ih : ∀ w v, runs (n+1) (w ++ [t] ++ [t]) (v ++ [t] ++ [t]) =
      9 * cost t n (w ++ [t] ++ [t]) * cost t n (v ++ [t] ++ [t]))
    (w v : List Mark) :
    runs (n+2) (w ++ [t]) (v ++ [t]) =
      9 * cost t (n+1) (w ++ [t]) * cost t (n+1) (v ++ [t]) := by
  rw [runs, cost, cost, nextRow, nextRow, ← nine_sum]
  apply congrArg sum3
  funext x
  apply congrArg sum3
  funext y
  by_cases hx : (cross (w ++ [t]) x).2.2 = true
  · by_cases hy : (cross (v ++ [t]) y).2.2 = true
    · obtain ⟨hi,hw⟩ := high_turn w x hx
      obtain ⟨hj,hv⟩ := high_turn v y hy
      have h := continue_high n ih (roll w x).1 (roll v y).1 _ _ hi hj
      simp only [meet, step, goal, center, hx, hy, hw, hv, Bool.true_and, if_true] at h ⊢
      exact h
    · simp [meet, step, hy]
  · simp [meet, step, hx]

theorem high_runs (n : Nat) :
    runs (n+2) [t] [t] = 9 * total t (n+1) * total t (n+1) := by
  have h (k) (w v : List Mark) :
      runs (k+1) (w ++ [t] ++ [t]) (v ++ [t] ++ [t]) =
      9 * cost t k (w ++ [t] ++ [t]) * cost t k (v ++ [t] ++ [t]) := by
    induction k generalizing w v with
    | zero => exact final_turn w v
    | succ k ih => exact high_step k ih (w ++ [t]) (v ++ [t])
  rw [← cost_initial]
  exact high_step n (h n) [] []

theorem low_initial (n : Nat) (i j : Mark) (hi : i ≠ t) (hj : j ≠ t) :
    runs n [i] [j] = total i n * total j n := by
  rw [← cost_initial i, ← cost_initial j, cost_low i hi, cost_low j hj]
  exact low_runs n [] [] i j hi hj

theorem first_return : episodes 1 = 7 := by decide

/-- Exact integer numerator over 4 · 9^(n+2), with subtraction avoided. -/
theorem return_law (n : Nat) :
    episodes (n+2) + fib (n+2)^2 = 18 * fib (n+1)^2 := by
  unfold episodes eligible
  simp only [best, high_runs, low_initial _ b b (by decide) (by decide),
    low_initial _ b a (by decide) (by decide), low_initial _ a b (by decide) (by decide),
    ordinary a (by decide), ordinary t (by decide)]
  calc
    _ = 9 * fib (n+1)^2 + (total b (n+2) + fib (n+2))^2 := by ring
    _ = _ := by rw [exceptional]; ring

end Distinctions.Observer.RallyGas.Trail
