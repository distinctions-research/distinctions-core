module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
One missing pair. Residual F s x is the output coefficient on x from the
shell of weight wt x - s, subtracting α·wt x only for upward shift one.
In the paper, C l says shell l belongs to the relevant cyclic space.
The lift from a physical contact to the hypotheses is separate.
-/
namespace OnePair

variable {X : Type} (n : Nat) (wt : X → Nat) (F : Nat → X → ℝ) (C : Nat → Prop)

/-- Values at sets containing the missing pair follow by inclusion-exclusion. -/
def Missing : Prop :=
  ∀ k, 2 ≤ k → k ≤ n → ∃ x a b c : X,
    wt x = k ∧ wt a < k ∧ wt b < k ∧ wt c < k ∧
    ∀ s, 0 < s → F s x = F s a + F s b - F s c

def Layer (l : Nat) : Prop :=
  ∀ s, 0 < s → ∀ x, wt x = l + s → F s x = 0

theorem step (limit : ∀ x, wt x ≤ n)
    (miss : Missing n wt F)
    (low : ∀ s x, wt x < s → F s x = 0)
    (unit : ∀ x, wt x = 1 → F 1 x = 0)
    (same : ∀ l, C l → ∀ s, 0 < s → ∀ x y,
       wt x = l + s → wt y = l + s → F s x = F s y)
    (l : Nat) (h : C l) (before : ∀ j, j < l → Layer wt F j) :
    Layer wt F l := by
  intro s hs x hx
  by_cases small : l + s < 2
  · have e : s = 1 := by omega
    rw [e]
    exact unit x (by omega)
  obtain ⟨y,a,b,c,hy,ha,hb,hc,eq⟩ :=
    miss (l+s) (by omega) (by have := limit x; omega)
  have prev : ∀ z, wt z < l + s → F s z = 0 := by
    intro z hz
    by_cases hz' : wt z < s
    · exact low s z hz'
    · exact before (wt z - s) (by omega) s hs z (by omega)
  rw [same l h s hs x y hx hy, eq s hs, prev a ha, prev b hb, prev c hc]
  norm_num

theorem closure (limit : ∀ x, wt x ≤ n)
    (miss : Missing n wt F)
    (low : ∀ s x, wt x < s → F s x = 0)
    (unit : ∀ x, wt x = 1 → F 1 x = 0)
    (same : ∀ l, C l → ∀ s, 0 < s → ∀ x y,
       wt x = l + s → wt y = l + s → F s x = F s y)
    (start : C 0)
    (advance : ∀ l, l < n → (∀ j, j ≤ l → C j) → Layer wt F l → C (l+1)) :
    ∀ l, l ≤ n → C l ∧ Layer wt F l := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl
    have prior : ∀ j, j < l → C j ∧ Layer wt F j :=
      fun j hj => ih j hj (by omega)
    have curr : C l := by
      cases l with
      | zero => exact start
      | succ k =>
        exact advance k hl (fun j hj => (prior j (by omega)).1)
          (prior k (by omega)).2
    exact ⟨curr, step n wt F C limit miss low unit same l curr
      (fun j hj => (prior j hj).2)⟩

end OnePair

#print axioms OnePair.step
#print axioms OnePair.closure
