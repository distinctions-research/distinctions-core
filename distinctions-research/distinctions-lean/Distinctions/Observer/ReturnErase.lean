module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# What can clear its own report?

A gate receives the visible part of a history and one old bit. It must
return the entire visible part unchanged. Distinguishability in this
view is necessary and sufficient for a reversible clearing gate.
-/

namespace Distinctions.Observer.ReturnErase

variable {X V : Type*}

def Clears (view : X → V) (report : X → Bool) : Prop :=
  ∃ gate : V × Bool ≃ V × Bool, ∀ x, gate (view x,report x) = (view x,false)

def unwrite (decode : V → Bool) : V × Bool ≃ V × Bool where
  toFun s := (s.1, s.2 ^^ decode s.1)
  invFun s := (s.1, s.2 ^^ decode s.1)
  left_inv s := by simp
  right_inv s := by simp

theorem criterion (view : X → V) (report : X → Bool) :
    Clears view report ↔ ∀ x y, view x = view y → report x = report y := by
  constructor
  · rintro ⟨g,h⟩ x y eq
    have H : g (view x,report x) = g (view y,report y) := by rw [h,h,eq]
    exact congrArg Prod.snd (g.injective H)
  · intro same
    classical
    let d := fun v => decide (∃ x, view x = v ∧ report x = true)
    refine ⟨unwrite d, fun x => ?_⟩
    have eq : d (view x) = report x := by
      cases h : report x with
      | true => exact decide_eq_true ⟨x,rfl,h⟩
      | false =>
        apply decide_eq_false
        rintro ⟨y,hy,t⟩
        exact Bool.noConfusion (t.symm.trans ((same y x hy).trans h))
    change (view x, report x ^^ d (view x)) = _
    rw [eq, Bool.xor_self]

/- The view travels with the right-moving sign. A nonnegative offset
counts sites behind it. Each site has both headings and all lanes.
The original left participant is now twice the flight time behind.
Lane permutations may depend on time but are known to the gate. -/
variable {L : Type*}

abbrev ArrayAt (L : Type*) := ℕ → Bool → L → Option Bool

def window (R : ℕ) (x : ArrayAt L) (j : Fin (R+1)) := x j.val

def hit : Option Bool → Option Bool → Bool
  | some a, some b => a == b
  | _, _ => false

def report (r : ℕ) (a b : L) (x : ArrayAt L) := hit (x 0 true a) (x (2*r) false b)

theorem direct (R r : ℕ) (a b : L) :
    Clears (window (L := L) R) (report r a b) ↔ 2*r ≤ R := by
  rw [criterion]
  constructor
  · intro ok
    by_contra! short
    let x : ArrayAt L := fun _ _ _ => some true
    let y : ArrayAt L := fun j _ _ => if j ≤ R then some true else some false
    have same : window R x = window R y := by
      funext j h l
      exact (if_pos (Nat.le_of_lt_succ j.isLt)).symm
    have wrong := ok x y same
    simp [report,x,y,hit, Nat.not_le.mpr short] at wrong
  · intro bound x y eq
    have at0 : x 0 = y 0 := congrFun eq ⟨0, Nat.succ_pos _⟩
    have at2 : x (2*r) = y (2*r) := congrFun eq ⟨2*r, Nat.lt_succ_of_le bound⟩
    unfold report
    rw [at0,at2]

end Distinctions.Observer.ReturnErase
