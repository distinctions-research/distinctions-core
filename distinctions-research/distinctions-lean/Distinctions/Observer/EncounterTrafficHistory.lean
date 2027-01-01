module

public import Distinctions.Observer.EncounterTrafficLift

@[expose] public section

/-!
# Comparing a visit with the entire past

The first component of a score marks a persistent label. Other
labels drift by three per period after orienting the path. For
scores spanning fewer than six units an equality from the remote
past either persists or is impossible. This reduces an infinite
history to two finite comparisons.
-/

namespace Distinctions.Observer.EncounterTraffic

abbrev Scores := Phase → Bool × ℤ

def visit (h : Scores) (n : ℤ) (t : Phase) : Bool × ℤ :=
  ((h t).1, (h t).2 + if (h t).1 then 0 else 3*n)

/-- Previous visits range over all integer periods. -/
def Fresh {X : Type} (A : ℤ → Phase → X) (n : ℤ) (t : Phase) : Prop :=
  ∀ m u, m < n ∨ (m = n ∧ u < t) → A m u ≠ A n t

abbrev Bounded (h : Scores) : Prop := ∀ u t, (h u).2 - (h t).2 < 6

abbrev First (h : Scores) (t : Phase) : Prop :=
  (∀ u, u < t → h u ≠ h t) ∧ (∀ u, visit h (-1) u ≠ h t)

theorem fresh_iff (h : Scores) (hb : Bounded h) (n : ℤ) (t : Phase) :
    Fresh (visit h) n t ↔ First h t := by
  constructor
  · intro hf
    constructor
    · intro u hu he
      apply hf n u (.inr ⟨rfl, hu⟩)
      simp [visit, he]
    · intro u he
      apply hf (n-1) u (.inl (by omega))
      simp only [visit, ← he, Prod.mk.injEq, true_and]
      split <;> omega
  · rintro ⟨ha, hp⟩ m u (hm | ⟨rfl, hu⟩) he
    · apply hp u
      have hh := hb u t
      simp only [visit, Prod.mk.injEq] at he
      refine Prod.ext ?_ ?_
      · exact he.1
      simp only [visit]
      have hs := he.2
      rw [he.1] at hs ⊢
      by_cases H : (h t).1 = true <;> simp [H] at hs ⊢ <;> omega
    · apply ha u hu
      simp only [visit, Prod.mk.injEq] at he
      apply Prod.ext he.1
      have hs := he.2
      rw [he.1] at hs
      omega

/-- Oriented core numbers on the two paths. -/
def bodies (r f : Bool) : Scores := fun t =>
  (false, if f then core (rep r f t) else -core (rep r f t))

/-- Both families have the same opponent scores in oriented coordinates. -/
def rivals (r : Bool) : Scores :=
  if r then ![(false,0), (false,1), (true,1), (false,1), (false,2),
             (false,3), (false,2), (false,3), (true,-1)]
  else ![(false,0), (true,-1), (false,0), (false,1), (true,1),
         (true,-1), (false,2), (false,3), (true,1)]

def orient (f : Bool) (z : Bool × ℤ) : Bool × ℤ :=
  (z.1 == f, if f then z.2 else -z.2)

set_option maxHeartbeats 1500000 in
theorem rival_table : ∀ r f t,
    orient f (job r (opposite (rep r f t))) = rivals r t := by decide

abbrev bodyDates (r : Bool) (t : Phase) : Prop :=
  if r then t = 1 ∨ t = 2 ∨ t = 5 else t = 4 ∨ t = 7 ∨ t = 8

abbrev rivalDates (r : Bool) (t : Phase) : Prop :=
  if r then t = 1 ∨ t = 4 ∨ t = 5 else t = 3 ∨ t = 6 ∨ t = 7

set_option maxHeartbeats 1200000 in
theorem body_table : ∀ r f,
    Bounded (bodies r f) ∧ ∀ t, First (bodies r f) t ↔ bodyDates r t := by decide

set_option maxHeartbeats 1200000 in
theorem partner_table : ∀ r, Bounded (rivals r) ∧
    ∀ t, First (rivals r) t ↔ rivalDates r t := by decide

end Distinctions.Observer.EncounterTraffic
