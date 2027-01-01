module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Spacing bought by the first completed visit

Use the travel coordinate as a ruler. An opening can be early for any
reason, but cannot be later than the visit from either neighbor.
This one-sided condition suffices for every pair of distinct origins.
-/

noncomputable section
namespace Distinctions.Observer.ReturnRoom

/-- The two releases are `t + p` and `t + m`. Neighboring centers are
separated by the bare travel time plus six chamber times. -/
structure Line where
  B : ℝ
  pos : 0 < B
  y : ℕ → ℝ
  t : ℕ → ℝ
  p : ℕ → ℝ
  m : ℕ → ℝ
  plus : ∀ i, p i ∈ Set.Icc 0 B
  minus : ∀ i, m i ∈ Set.Icc 0 B
  left : ∀ i, t (i+1) ≤ t i + p i + (y (i+1) - y i) - 2*B
  right : ∀ i, t i ≤ t (i+1) + m (i+1) + (y (i+1) - y i) - 2*B

namespace Line
variable (s : Line) {i j k : ℕ}

def P (i : ℕ) := s.t i + s.p i - s.y i
def Q (i : ℕ) := s.t i + s.m i + s.y i
def time (i j : ℕ) := (s.P i + s.Q j) / 2

/-- Both releases at the neighboring origin fit ahead of the incoming
traveler. Including the opposite release is essential at a first meeting. -/
theorem step (i : ℕ) :
    s.P (i+1) + s.B ≤ s.P i ∧ s.Q i + s.B ≤ s.Q (i+1) ∧
    s.t (i+1) + s.m (i+1) - s.y (i+1) + s.B ≤ s.P i ∧
    s.t i + s.p i + s.y i + s.B ≤ s.Q (i+1) := by
  unfold P Q
  have hp := s.plus
  have hm := s.minus
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [s.left i, (hp (i+1)).2]
  · linarith only [s.right i, (hm i).2]
  · linarith only [s.left i, (hm (i+1)).2]
  · linarith only [s.right i, (hp i).2]

theorem spacing (h : i < j) : s.P j + s.B ≤ s.P i ∧ s.Q i + s.B ≤ s.Q j := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨(s.step i).1, (s.step i).2.1⟩
  | succ j _ ih =>
    constructor <;> linarith only [ih.1, ih.2, (s.step j).1, (s.step j).2.1, s.pos]

/-- At least half a chamber time has elapsed since each release. -/
theorem released (h : i < j) :
    s.t i + s.p i + s.B/2 ≤ s.time i j ∧
    s.t j + s.m j + s.B/2 ≤ s.time i j := by
  induction j, h using Nat.le_induction with
  | base =>
    have a := (s.step i).2.2
    unfold time P Q at *
    constructor <;> linarith only [a.1, a.2]
  | succ j hij ih =>
    unfold time at *
    constructor
    · linarith only [ih.1, (s.step j).2.1, s.pos]
    · have a := (s.step j).2.2.1
      have b := (s.spacing hij).1
      unfold P Q at *
      linarith only [a, b, s.pos]

/-- The centered intervals have duration B/2 and disjoint interiors.
The first inequality follows a positive traveler and the second a negative. -/
theorem intervals (h : i < j) (k : ℕ) :
    s.time k i + s.B/4 ≤ s.time k j - s.B/4 ∧
    s.time j k + s.B/4 ≤ s.time i k - s.B/4 := by
  unfold time
  constructor <;> linarith only [(s.spacing h).1, (s.spacing h).2]

theorem parent (i : ℕ) (wake : s.t (i+1) = s.t i + s.p i +
    (s.y (i+1) - s.y i) - 2*s.B) :
    s.P i - s.P (i+1) = 2*s.B - s.p (i+1) ∧
    s.P i - s.P (i+1) ∈ Set.Icc s.B (2*s.B) ∧
    s.P i - s.P (i+1) < 5*s.B/2 := by
  unfold P
  have hp := s.plus (i+1)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> linarith only [wake, hp.1, hp.2, s.pos]

end Line

/-- With `m` chambers per side the parent clears one while opening the
station. The daughter needs its release stroke in addition to its half.
Quantifying over the entire stroke, including its endpoint, gives a sharp bound. -/
theorem uniform_clearance {B : ℝ} (h : 0 < B) (m : ℕ) :
    (∀ d ∈ Set.Icc (0 : ℝ) B, B ≤ (m - 1 : ℝ)*B - d) ↔ 3 ≤ m := by
  constructor
  · intro clear
    have a := clear B ⟨h.le, le_rfl⟩
    have b : (3 : ℝ) ≤ m := le_of_mul_le_mul_right (by linarith only [a]) h
    exact_mod_cast b
  · intro many d hd
    have b : (3 : ℝ) ≤ m := by exact_mod_cast many
    linarith only [mul_le_mul_of_nonneg_right b h.le, hd.2]

end Distinctions.Observer.ReturnRoom
