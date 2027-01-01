module

public import Distinctions.Observer.ReturnHome

@[expose] public section

/-!
# Recurrence without prepared siblings

Compare one trajectory with itself two laps later. Its two keys and its
discrepancy coincide for even circumference. Only a common translation
can remain. The first output of the positive ray shows that this offset is constant.
-/
namespace Distinctions.Observer.ReturnHome.Orbit

local infixl:65 " ⊞ " => add

/-- Two configurations with equal observables differ by this one word. -/
def translate (w : Word) (t : State) : State :=
  ((w ⊞ t.1.1, S w ⊞ t.1.2), (w ⊞ t.2.1, w ⊞ t.2.2))

theorem solve {a b c d : Word} (e : a ⊞ b = c ⊞ d) :
    a = (b ⊞ d) ⊞ c := by
  have h := congrArg (add b) e
  rw [cancel_inside, add_comm c d, ← add_assoc] at h
  exact h

theorem fiber (s t : State) (p : plusKey s.1 = plusKey t.1)
    (m : minusKey s.2 = minusKey t.2) (e : defect s = defect t) :
    s = translate (s.1.1 ⊞ t.1.1) t := by
  have b := solve (show s.2.1 ⊞ s.1.1 = t.2.1 ⊞ t.1.1 by
    rw [add_comm, add_comm t.2.1]; exact e)
  have x := solve p
  rw [← S_add] at x
  have y := solve m
  rw [b, add_assoc (s.1.1 ⊞ t.1.1) t.2.1, add_self, add_zero] at y
  exact Prod.ext (Prod.ext (by simp [translate, add_assoc]) x) (Prod.ext b y)

theorem twice (w : Word) (t : State) : translate w (translate w t) = t := by
  simp [translate]

variable (B : Nat → State)

theorem plus (i n k : Nat) :
    plusKey (propagate B i (n+k)).1 = plusKey (propagate B i n).1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (plus_preserved _).trans ih

theorem minus (i n k : Nat) :
    minusKey (propagate B i (n+2*k)).2 = minusKey (propagate B (i+2*k) n).2 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, propagate]
    dsimp only
    rw [minus_swapped, propagate, minus_swapped, S_twice, ih, show i+1+1+2*k = i+(2*k+2) by omega]

theorem fault (i n k : Nat) :
    defect (propagate B i (n+4*k)) = defect (propagate B (i+2*k) n) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ, show n+(4*k+4) = n+4*k+2+2 by omega,
      defect_travels, defect_travels, S_twice, ih, show i+1+1+2*k = i+(2*k+2) by omega]

variable {N : Nat} (period : ∀ i, B (i+N) = B i)
include period

theorem space (i n : Nat) : propagate B (i+N) n = propagate B i n := by
  induction n generalizing i with
  | zero => exact period i
  | succ n ih => rw [propagate, Nat.add_right_comm i N, ih, ih, propagate]

variable (even : ∃ k, N = 2*k)
include even

def offset (B : Nat → State) (N i n : Nat) : Word :=
  (propagate B i (n+2*N)).1.1 ⊞ (propagate B i n).1.1

theorem after_two (i n : Nat) :
    propagate B i (n+2*N) = translate (offset B N i n) (propagate B i n) := by
  apply fiber
  · exact plus B i n _
  · rw [minus, Nat.two_mul, ← Nat.add_assoc, space B period, space B period]
  · obtain ⟨k,rfl⟩ := even
    rw [show 2*(2*k) = 4*k by omega, fault, space B period]

theorem step (i n : Nat) :
    offset B N i (n+1) = offset B N i n := by
  have e := congrArg (fun t : State => t.1.1) (after_two B period even i (n+1))
  rw [Nat.add_right_comm n 1 (2*N), propagate, after_two B period even i n] at e
  change offset B N i n ⊞ (propagate B i n).2.2 =
    offset B N i (n+1) ⊞ (propagate B i n).2.2 at e
  have h := congrArg (fun z => z ⊞ (propagate B i n).2.2) e.symm
  simpa [add_assoc] using h

theorem constant (i n k : Nat) : offset B N i (n+k) = offset B N i n := by
  induction k with
  | zero => rfl
  | succ k ih => exact (step B period even i _).trans ih

theorem adjacent (i n : Nat) : offset B N i (n+1) = S (offset B N (i+1) n) := by
  have e := congrArg (fun t : State => t.2.1) (after_two B period even i (n+1))
  rw [Nat.add_right_comm n 1 (2*N), propagate, after_two B period even (i+1) n] at e
  change S (offset B N (i+1) n) ⊞ (propagate B (i+1) n).1.2 =
    offset B N i (n+1) ⊞ (propagate B (i+1) n).1.2 at e
  have h := congrArg (fun z => z ⊞ (propagate B (i+1) n).1.2) e.symm
  simpa [add_assoc] using h

/-- One comparison of a two-bit word decides recurrence of the full array. -/
theorem one_probe :
    (∀ i n, propagate B i (n+2*N) = propagate B i n) ↔
      (propagate B 0 (2*N)).1.1 = (B 0).1.1 := by
  constructor
  · intro h
    simpa [propagate] using congrArg (fun t : State => t.1.1) (h 0 0)
  · intro e i n
    have h : offset B N i 0 = zero := by
      induction i with
      | zero => simp [offset, e, propagate]
      | succ i ih =>
        have f := adjacent B period even i 0
        rw [step B period even, ih] at f
        exact congrArg S f.symm
    have a := constant B period even i 0 n
    rw [Nat.zero_add, h] at a
    rw [after_two B period even, a]
    simp [translate]

/-- Every launch on an even ring recurs in four laps. -/
theorem four (i n : Nat) :
    propagate B i (n+4*N) = propagate B i n := by
  rw [show n+4*N = n+2*N+2*N by omega, after_two B period even, constant B period even i n (2*N),
    after_two B period even i n, twice]

omit even in
/-- Use the double cover for a ring of any size. -/
theorem eight (i n : Nat) :
    propagate B i (n+8*N) = propagate B i n := by
  have h : ∀ j, B (j+2*N) = B j := by
    intro j
    rw [Nat.two_mul, ← Nat.add_assoc, period, period]
  rw [show 8*N = 4*(2*N) by omega]
  exact four B h ⟨N,rfl⟩ i n

/-- A single bad bit at one incoming pair. -/
def pulse (m i : Nat) : State :=
  (((decide (i % m = 0),false),zero),(zero,zero))

omit period even in
theorem pulse_period (m i : Nat) : pulse m (i+m) = pulse m i := by
  simp [pulse]

end Distinctions.Observer.ReturnHome.Orbit
