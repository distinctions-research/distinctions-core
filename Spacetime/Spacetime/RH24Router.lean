module

public import Std

@[expose] public section

/- Algebraic portion of the traffic bound. Inputs in the inequalities
are already reduced squared norms. The quantum reductions are in the paper. -/
namespace ReturnHome24.Router
open Lean.Grind
set_option maxHeartbeats 2000000

abbrev D := Bool × Bool
def plus (i j : D) : D := (i.1 != j.1, i.2 != j.2)
def phase (i : D) : Int := if i.1 && i.2 then -1 else 1
def chi (l i : D) : Int := if (l.1 && i.2) != (l.2 && i.1) then -1 else 1
def tot (u : D → Int) :=
  u (false, false) + u (true, false) + u (false, true) + u (true, true)

theorem character : ∀ k m j, phase (plus k m)*phase (plus k j) =
    phase m * phase j * chi k (plus m j) := by rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
theorem inversion : ∀ i j, tot (fun l => chi l i * chi l j) =
    if i=j then 4 else 0 := by rintro ⟨a,b⟩ ⟨c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem blind : ∀ i, (tot (fun l => chi l i)) - 1 =
    if i=(false,false) then 3 else -1 := by rintro ⟨a,b⟩; cases a <;> cases b <;> decide
theorem displacement : ∀ j k m, plus (plus j k) (plus k m)=plus m j := by rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

section Bound
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

theorem independent (p f a b : R) (h : 4*p=4*a+1-b) (hab : a ≤ b)
    (haf : a ≤ f) : 4*p ≤ 1+3*f := by grind
theorem classical (p f : R) (h : 4*p≤1+3*f) (hb : 2*f≤1) :
    8*p ≤ 5 := by grind
theorem rational (p f a b : R) (h : 324*p ≤ 324*a+256*(b-a)+161*(1-b))
    (ha : a ≤ f) (hb : b ≤ 1) : 81*p ≤ 64+17*f := by grind
theorem rationalEB (p f : R) (h : 81*p ≤ 64+17*f) (hf : 2*f ≤ 1) :
    162*p ≤ 145 := by grind
omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem correlationGap (p f a b h : R) :
    h+(1-h)*f-p=(1-h)*(f-a)+h*(b-a)+(a+h*(1-b)-p) := by grind
end Bound

#print axioms character
#print axioms inversion
#print axioms blind
#print axioms displacement
#print axioms independent
#print axioms classical
#print axioms rational
#print axioms rationalEB
#print axioms correlationGap
end ReturnHome24.Router
