module

public import Distinctions.Observer.ReturnHome

@[expose] public section

/-!
# A lap acts by translation

For a periodic launch an even lap adds the same word at every depth of a
fixed ray. Two laps cancel. A single lap suffices precisely when all these
translations vanish. This concerns the prepared records, in visit time.
-/

namespace Distinctions.Observer.ReturnHome

local infixl:65 " ⊞ " => add

/-- The old discrepancy is a workspace. The temporary signal is read
between the two XORs. The identity holds even when the space is dirty. -/
theorem borrow (a x b y signal : Word) :
    let work := (a ⊞ b) ⊞ signal
    let restored := work ⊞ signal
    let q := x ⊞ S (y ⊞ b)
    ((y, S restored ⊞ q), (x, q)) = meet ((a,x),(b,y)) := by
  dsimp only [meet]
  rw [add_assoc (a ⊞ b), add_self, add_zero, add_comm x (S (y ⊞ b)),
    ← add_assoc, ← S_add, add_comm y b, add_assoc a b, cancel, add_comm a y, add_comm _ x]

variable (W : Nat → Word)

theorem alt_shift {N : Nat} (period : ∀ i, W (i+N) = W i) (i n : Nat) :
    alt W (i+N) n = alt W i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [alt, period, Nat.add_right_comm i N 1, ih, alt]

theorem alt_pair (i n : Nat) :
    alt W i (n+2) = (W i ⊞ S (W (i+1))) ⊞ alt W (i+2) n := by
  rw [alt, alt, S_add, S_twice, add_assoc]

/-- An even cut leaves the orientation unchanged. -/
theorem alt_append (i k n : Nat) :
    alt W i (2*k+n) = alt W i (2*k) ⊞ alt W (i+2*k) n := by
  induction k generalizing i with
  | zero => simp [alt]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_right_comm (2*k) 2 n, alt_pair, ih, alt_pair,
      ← add_assoc (W i ⊞ _), show i+2+2*k = i+(2*k+2) by omega]

variable {N : Nat} (period : ∀ i, W (i+N) = W i)
include period

theorem lap (even : ∃ k, N = 2*k) (i n : Nat) :
    alt W i (N+n) = alt W i N ⊞ alt W i n := by
  obtain ⟨k, rfl⟩ := even
  rw [alt_append, alt_shift W period]

/-- Exact criterion for the complete prepared state to repeat in one lap. -/
theorem one_lap (even : ∃ k, N = 2*k) :
    (∀ i n, incoming W i (N+n) = incoming W i n) ↔
      ∀ i, alt W i N = zero := by
  constructor
  · intro h i
    have eq := h i 0
    rw [stream, stream] at eq
    have e : alt W i (N+1) = W i := by
      simpa [form, alt] using congrArg (fun t : State => t.1.2) eq
    rw [lap W period even, show alt W i 1 = W i by simp [alt]] at e
    have := congrArg (fun z => z ⊞ W i) e
    simpa [add_assoc] using this
  · intro h i n
    rw [stream, stream]
    simp only [form, Nat.add_assoc N n 1, lap W period even, h, zero_add]

theorem two_laps (even : ∃ k, N = 2*k) (i n : Nat) :
    alt W i (2*N+n) = alt W i n := by
  rw [Nat.two_mul, Nat.add_assoc, lap W period even, lap W period even, cancel]

theorem ring (even : ∃ k, N = 2*k) (i n : Nat) :
    incoming W i (2*N+n) = incoming W i n := by
  rw [stream, stream]
  simp only [form, Nat.add_assoc (2*N) n 1, two_laps W period even]

/-- Move the cut of an even lap one origin to the right. Only the
orientation of the accumulated word changes. -/
theorem move_cut (even : ∃ k, N = 2*k) (i : Nat) :
    alt W (i+1) N = S (alt W i N) := by
  have e := lap W period even i 1
  rw [alt, show alt W i 1 = W i by simp [alt], add_comm _ (W i)] at e
  have p := congrArg (fun t => S (W i ⊞ t)) e
  simpa using p

theorem test_one_cut (even : ∃ k, N = 2*k) :
    (∀ i n, incoming W i (N+n) = incoming W i n) ↔ alt W 0 N = zero := by
  rw [one_lap W period even]
  refine ⟨fun h => h 0, fun h i => ?_⟩
  induction i with
  | zero => exact h
  | succ i ih => rw [move_cut W period even, ih, S_zero]

theorem double_period (i : Nat) : W (i+2*N) = W i := by
  rw [Nat.two_mul, ← Nat.add_assoc, period, period]

/-- On an odd ring, the second lap reads every letter in the opposite
orientation. Two laps close exactly when the first sum is symmetric. -/
theorem odd_ring (odd : ∃ k, N = 2*k+1) :
    (∀ i n, incoming W i (2*N+n) = incoming W i n) ↔
      S (alt W 0 N) = alt W 0 N := by
  rw [test_one_cut W (double_period W period) ⟨N,rfl⟩]
  have e : alt W 0 (2*N) = alt W 0 N ⊞ S (alt W 0 N) := by
    obtain ⟨k,rfl⟩ := odd
    rw [Nat.two_mul, Nat.add_assoc (2*k) 1, alt_append,
      Nat.add_comm 1 (2*k+1), alt, show 0+2*k+1 = 0+(2*k+1) by omega,
      alt_shift W period, ← add_assoc, alt_append W 0 k 1]
    simp [alt]
  rw [e]
  constructor
  · intro h
    have p := congrArg (add (alt W 0 N)) h
    simpa using p
  · intro h
    rw [h, add_self]

theorem four_laps (i n : Nat) :
    incoming W i (4*N+n) = incoming W i n := by
  rw [show 4*N = 2*(2*N) by omega]
  exact ring W (double_period W period) ⟨N,rfl⟩ i n

omit period in
/-- A three-site launch really needs more than two laps. -/
theorem three_sites :
    let launch := fun i : Nat => (decide (i % 3 = 0), false)
    ¬ ∀ i n, incoming launch i (2*3+n) = incoming launch i n := by
  intro launch
  rw [odd_ring launch (N := 3) (by intro i; simp [launch]) ⟨1,rfl⟩]
  decide

end Distinctions.Observer.ReturnHome
