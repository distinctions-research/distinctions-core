module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.Group.Basic

@[expose] public section

/-!
# What the determinant test costs

Take cancellation of the mixed determinant phase as a hypothesis
in each lender exchange sector. The sign gate needs even dimensions.
The quarter-turn gate needs multiples of four. This arithmetic step
places no restriction on generators outside that model.
-/

namespace Distinctions.Observer.EncounterLoan

theorem dimensions {d : ℕ} (hd : 0 < d) :
    ((d*(d+1)/2)%2 = 0 ∧ (d*(d-1)/2)%2 = 0 ↔ d%4 = 0) ∧
    ((d*(d+1)/2)%4 = 0 ∧ (d*(d-1)/2)%4 = 0 ↔ d%8 = 0) := by
  have h₁ : d*(d+1)%8 = (d%8*((d+1)%8))%8 := Nat.mul_mod _ _ _
  have h₂ : d*(d-1)%8 = (d%8*((d-1)%8))%8 := Nat.mul_mod _ _ _
  have all : ∀ a b c : Fin 8,
      (a.val+1)%8 = b.val → (c.val+1)%8 = a.val →
      (((a.val*b.val)%8)%4 ≤ 1 ∧ ((a.val*c.val)%8)%4 ≤ 1 ↔ a.val%4 = 0) ∧
      ((a.val*b.val)%8 ≤ 1 ∧ (a.val*c.val)%8 ≤ 1 ↔ a.val = 0) := by decide
  have e := all ⟨d%8,by omega⟩ ⟨(d+1)%8,by omega⟩ ⟨(d-1)%8,by omega⟩
    (by dsimp; omega) (by dsimp; omega)
  dsimp only at e
  rw [← h₁,← h₂] at e
  omega

/-- Independent arms cannot implement an exceptional phase only at 00. -/
theorem joint {G : Type*} [Group G] (left right : Bool → G)
    (a : left false * right true = 1) (b : left true * right false = 1)
    (c : left true * right true = 1) : left false * right false = 1 := by
  rw [mul_left_cancel (b.trans c.symm),a]

end Distinctions.Observer.EncounterLoan
