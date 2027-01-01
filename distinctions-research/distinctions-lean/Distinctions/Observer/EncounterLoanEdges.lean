module

public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Bounds.Defs

@[expose] public section

/-!
# Pairing successive crossings on an eligible diagonal

A candidate edge must share neither endpoint with another loan.
On a run we choose one end and work inwards. The count is agnostic
about how ties on even runs are broken. The timing estimates use
units of one hundredth of the minimum collision gap.
-/

namespace Distinctions.Observer.EncounterLoan

def disjoint : List Bool → Prop
  | [] => True
  | [_] => True
  | a :: b :: w => (a && b) = false ∧ disjoint (b :: w)

def count : List Bool → ℕ
  | [] => 0
  | a :: w => a.toNat + count w

theorem tail_free (a : Bool) (w : List Bool) (h : disjoint (a :: w)) : disjoint w := by
  cases w with
  | nil => trivial
  | cons b v => exact h.2

theorem upper (w : List Bool) (h : disjoint w) : count w ≤ (w.length+1)/2 := by
  match w with
  | [] => exact Nat.zero_le _
  | [a] => cases a <;> decide
  | a :: b :: v =>
    have ih := upper v (tail_free b v h.2)
    have pair : a.toNat + b.toNat ≤ 1 := by
      have ne := h.1
      cases a <;> cases b <;> first | decide | contradiction
    simp only [count,List.length_cons]
    omega

def alternate : ℕ → List Bool
  | 0 => []
  | 1 => [true]
  | n+2 => true :: false :: alternate n

theorem exact_run (n : ℕ) :
    (alternate n).length = n ∧ disjoint (alternate n) ∧ count (alternate n) = (n+1)/2 := by
  match n with
  | 0 => exact ⟨rfl,trivial,rfl⟩
  | 1 => exact ⟨rfl,trivial,rfl⟩
  | k+2 =>
    obtain ⟨hl,hd,hc⟩ := exact_run k
    rw [alternate]
    refine ⟨by simp [hl],⟨rfl,?_⟩,?_⟩
    · generalize alternate k = w at *
      cases w with
      | nil => trivial
      | cons b v => exact ⟨rfl,hd⟩
    · simp only [count,Bool.toNat_false,Bool.toNat_true]
      omega

theorem optimal (n : ℕ) :
    IsGreatest {k | ∃ w : List Bool, w.length = n ∧ disjoint w ∧ count w = k} ((n+1)/2) := by
  refine ⟨⟨alternate n,exact_run n⟩,?_⟩
  rintro _ ⟨w,rfl,h,rfl⟩
  exact upper w h

/-- Times are offsets before collision. Each hold overlaps its
partner for at least two units. The first stage ends at least five
units before the second begins, even across the two partners. -/
theorem clearance (a b : ℚ) (ha : 100 ≤ a) (hb : 100 ≤ b) (ea : a ≤ 110) (eb : b ≤ 110) :
    let d := a-b
    max 54 (54+d) + 2 ≤ min 66 (66+d) ∧
    max 19 (19+d) + 2 ≤ min 31 (31+d) ∧
    max 35 (35+d) + 5 ≤ min 50 (50+d) ∧
    max 0 d + 5 ≤ min 15 (15+d) ∧
    max 70 (70+d) ≤ 80 := by
  dsimp only
  simp only [le_min_iff,max_le_iff,← max_add_add_right]
  repeat' apply And.intro
  all_goals linarith

end Distinctions.Observer.EncounterLoan
