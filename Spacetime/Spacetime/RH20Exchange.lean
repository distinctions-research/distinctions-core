module

public import Std

@[expose] public section

/-! ReturnHome XX. Order preservation, local inference and response arithmetic. -/
namespace ReturnHome20.Exchange
open Lean.Grind
set_option maxHeartbeats 1000000

def signs (x y : Bool) := x ^^ y
theorem enable (a b c : Bool) (h : signs a b = true) :
    signs a c = !(signs b c) := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

structure Cell (α : Type) where
  species : Bool
  job : α
variable {α : Type}
def view (s : Bool) (w : List (Cell α)) : List α :=
  (w.filter (fun c => c.species == s)).map Cell.job

theorem join (s : Bool) (u v : List (Cell α)) :
    view s (u++v) = view s u ++ view s v := by simp [view]

inductive Pass : List (Cell α) → List (Cell α) → Prop
| idle (u : List (Cell α)) : Pass u u
| step (u v : List (Cell α)) (a b : Cell α) (h : a.species ≠ b.species) :
    Pass (u ++ a :: b :: v) (u ++ b :: a :: v)
| seq {u v w : List (Cell α)} (p : Pass u v) (q : Pass v w) : Pass u w

theorem preserve (s : Bool) {u v : List (Cell α)} (h : Pass u v) :
    view s u = view s v := by
  induction h with
  | idle => rfl
  | seq _ _ ih jh => exact ih.trans jh
  | step a b x y neq =>
    rw [join, join]
    cases hx : x.species <;> cases hy : y.species <;> cases s <;>
      simp_all [view]

theorem recover (s : Bool) {u v w : List (Cell α)}
    (h : Pass u v) (k : Pass u w) : view s v = view s w :=
  (preserve s h).symm.trans (preserve s k)

theorem incidence (m n : Int) (a b : Bool) :
    (m - (if a then 1 else 0) - n).natAbs +
    (m - n + (if b then 1 else 0)).natAbs =
    (m-n).natAbs + (m-(if a then 1 else 0)-n+(if b then 1 else 0)).natAbs +
    (if a && b && (m==n) then 2 else 0) := by
  by_cases h : m=n <;> cases a <;> cases b <;> simp [h] <;> omega

section Ring
variable {K : Type} [CommRing K]
theorem force (a b c d : K) (h : a*b=0) (k : a*b+c*d=0) (x : b≠0) (y : c≠0)
    (nz : ∀ s t : K, s*t=0 → s=0 ∨ t=0) : a=0 ∧ d=0 := by
  have ha := nz _ _ h
  have hd := nz c d (by grind)
  grind
theorem loss (x y p q : K) (h : 2*p=x+y) (k : 4*q=2*x+y) :
    4*(p-q)=y := by grind
theorem sectors (b m x y : K) (h : 3*x=b-m) (k : 3*y=b+2*m) :
    3*(y-x)=3*m ∧ 3*(y+2*x)=3*b := by grind
theorem rates (a b h g : K) (u : a*(h-a)=g) (v : b*(h-b)=g)
    (nz : ∀ s t : K, s*t=0 → s=0 ∨ t=0) : a=b ∨ a+b=h := by
  have z := nz (a-b) (h-a-b) (by grind)
  grind
theorem fourth (h d g : K) (u : d*(h-d)=g) :
    6*h^2+2*(h^2+2*d*(h-d))=8*h^2+4*g := by grind
end Ring
#print axioms enable
#print axioms join
#print axioms preserve
#print axioms recover
#print axioms incidence
#print axioms force
#print axioms loss
#print axioms sectors
#print axioms rates
#print axioms fourth
end ReturnHome20.Exchange
