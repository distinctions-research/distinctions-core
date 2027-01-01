module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Paired releases suppress optional traffic

An earlier exchange constrains every lane separately. The two frames
therefore give each material a parity that changes on every encounter.
Equal depths lock the two participants out of agreement. One more
occupied exchange, on just one heading, breaks that lock.
-/

namespace Distinctions.Observer.ReturnRoom.Frame

/-- Contributions of one lane before and after a worker turn. -/
def count (a a' h p : Bool) : ℕ :=
  (a ^^ p).toNat + (a' ^^ (p ^^ h)).toNat

/-- The interface requires a total of two exposed workers on each
facing pair. Either count convention gives the same total. -/
def closes (h a b a' b' : Bool) : Prop :=
  ∀ p q, count a a' h p + count b b' h q = 2

theorem turn (h a b a' b' : Bool) :
    closes h a b a' b' ↔ a' = (!a ^^ h) ∧ b' = (!b ^^ h) := by
  unfold closes
  cases h <;> cases a <;> cases b <;> cases a' <;> cases b' <;> decide

/-- The auxiliary worker changes ends between visits. -/
theorem ninth (a z a' : Bool) :
    a.toNat + z.toNat + a'.toNat + (!z).toNat = 2 ↔ a' = !a := by
  cases a <;> cases z <;> cases a' <;> decide

abbrev Mark := Bool × Bool

def parity (x : Mark) := x.1 ^^ x.2

def allowed (x y : Mark) (p q : Bool) : Prop :=
  (x.1 ^^ p) ≠ (y.1 ^^ q) ∧ (x.2 ^^ p) ≠ (y.2 ^^ q)

/-- A single parity decides whether the unique first-frame matching
works on both frames. -/
theorem matching (x y : Mark) (p q : Bool) :
    allowed x y p q ↔ parity x = parity y ∧ q = (!p ^^ x.1 ^^ y.1) := by
  unfold allowed
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> cases q <;> decide

theorem compatible (x y : Mark) :
    (∀ p, ∃! q, allowed x y p q) ↔ parity x = parity y := by
  constructor
  · intro h
    obtain ⟨q, ok, _⟩ := h false
    exact ((matching x y false q).mp ok).1
  · intro h p
    exact ⟨_, (matching x y p _).mpr ⟨h, rfl⟩,
      fun q ok => ((matching x y p q).mp ok).2⟩

def update (extra : Bool) (x : Mark) : Mark :=
  (if extra then x.1 else !x.1, x.2)

/-- The first two hypotheses pay for all eight facing pairs. -/
theorem transitions (x y u v : Mark)
    (one : closes false x.1 y.1 u.1 v.1)
    (two : closes true x.2 y.2 u.2 v.2) :
    u = update false x ∧ v = update false y := by
  have e := (turn ..).mp one
  have f := (turn ..).mp two
  constructor <;> apply Prod.ext <;> simp [update, e.1, e.2, f.1, f.2]

theorem repaired (x u : Mark) (z : Bool) (e : u = update false x) (a : Bool)
    (duty : u.1.toNat + z.toNat + a.toNat + (!z).toNat = 2) :
    (a, u.2) = update true x := by
  rw [(ninth ..).mp duty, e]
  simp [update]

/-- Compare the two materials after `n` previous encounters. Their
other partners need never have met one another. -/
def after (extra : Bool) (x : Mark) : ℕ → Mark
  | 0 => x
  | n+1 => update extra (after extra x n)

theorem parity_step (extra : Bool) (x : Mark) :
    parity (update extra x) = if extra then parity x else !(parity x) := by
  obtain ⟨a,b⟩ := x
  cases extra <;> cases a <;> cases b <;> rfl

theorem service (x y : Mark) (start : parity x ≠ parity y) (extra : Bool) (n : ℕ) :
    (∀ p, ∃! q, allowed (after extra x n) (after false y n) p q) ↔
      extra = true ∧ (n+1) % 2 = 0 := by
  rw [compatible]
  induction n with
  | zero => simp [after, start]
  | succ n ih =>
    rw [after, after, parity_step, parity_step]
    cases extra
    · simpa using ih
    · simp only [if_true, Bool.false_eq_true, if_false, true_and] at ih ⊢
      rw [show (n+1+1)%2 = 0 ↔ ¬(n+1)%2 = 0 by omega, ← ih]
      cases parity (after true x n) <;> cases parity (after false y n) <;> decide

/-- Enabled contacts in one row of the triangular array. -/
theorem row (n : ℕ) :
    (∑ i ∈ Finset.range n, if (i+1)%2 = 0 then 1 else 0 : ℕ) = n/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split <;> omega

/-- Exact finite population count, before taking any rate limit. -/
theorem population (n : ℕ) :
    (∑ k ∈ Finset.range n, k/2) = (n/2)*((n-1)/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]
    by_cases h : n = 0
    · subst n; rfl
    · rw [show (n+1)/2 = (n-1)/2+1 by omega]
      ring

end Distinctions.Observer.ReturnRoom.Frame

