module

public import Std

@[expose] public section

/- Finite algebraic parts of Which Way Does a Repair Point?
   No claim about percolation, limits, or entropy is certified here.
   The integer-lift identities descend modulo q. -/
namespace RepairOrder
structure Cell where
  u : Int
  y : Int
  z : Int
  w : Int
  b : Int

def act (c : Cell) : Cell :=
  ⟨c.y, c.u, c.z+c.u-c.y, c.w+c.u-c.y, c.b⟩

theorem reciprocal (c : Cell) : act (act c) = c := by
  cases c
  simp only [act, Cell.mk.injEq]
  repeat first | constructor | rfl | omega

theorem preserve (c : Cell) : (act c).z + (act c).u = c.z + c.u ∧
    (act c).w + (act c).u = c.w + c.u ∧ (act c).u + (act c).y = c.u + c.y := by
  simp only [act]
  omega

theorem witness (c : Cell) (ok : c.b = c.u + c.y) :
    c.b - c.u = c.y ∧ (act c).b - (act c).u = (act c).y := by
  simp only [act]
  omega

theorem working (c : Cell) : (act c).z = c.z + c.u ↔ c.y = 0 := by
  simp only [act]
  omega

variable {α V : Type}
def good (zero : α) (x y : α) (s : Bool) : Prop :=
  if s then y = zero else x = zero

theorem reverses (zero x y : α) (s : Bool) :
    good zero x y s ↔ good zero y x (!s) := by
  cases s <;> simp [good]

theorem aligned (zero x y : α) (s t : Bool)
    (hs : good zero x y s) (ht : good zero x y t)
    (ac : x ≠ zero ∨ y ≠ zero) : s = t := by
  cases s <;> cases t <;> simp [good] at * <;> rcases ac with h | h <;> contradiction

theorem eligible {E : Type} (zero : α) (u y : E → α) (t : E → E → Prop) :
    (∀ e f, t e f → u e = zero ∨ y f = zero) ↔
    (∀ e, u e ≠ zero → ∀ f, t e f → y f = zero) := by
  constructor
  · intro h e ne f ef
    exact (h e f ef).resolve_left ne
  · intro h e f ef
    by_cases he : u e = zero
    · exact Or.inl he
    · exact Or.inr (h e he f ef)

theorem two_contacts : 2 * 7^2 > (9:Nat)^2 := by decide
theorem three_contacts : 2 * 7^3 < (9:Nat)^3 := by decide
theorem nine_contacts : 2 * 25^9 > (27:Nat)^9 := by decide
theorem ten_contacts : 2 * 25^10 < (27:Nat)^10 := by decide
end RepairOrder
