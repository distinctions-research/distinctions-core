module

public import Std

@[expose] public section
namespace ReturnHome23.Encounter
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
abbrev Digit := Fin 4
def l : Digit → Digit → Digit
  | 0, 0 => 0 | 0, 1 => 3 | 0, 2 => 1 | 0, 3 => 2
  | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 3 | 1, 3 => 0
  | 2, 0 => 3 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 1
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 0 | 3, 3 => 3
def f (u a x b : Digit) := if u=x then l a b else a

theorem diagonal : ∀ a, l a a=a := by decide
theorem selfInverse : ∀ a b, l (l a b) (l b a)=a := by decide
theorem left : ∀ a b c, l a b=l a c → b=c := by decide
theorem right : ∀ a b c, l a c=l b c → a=b := by decide
theorem blank : ∀ (a b c : Bool), ((!a) != b) = (a != c) → b = (!c) := by decide
theorem noDouble : ∀ a b u, l a b=u → l b a=u → a=u ∧ b=u := by decide
theorem reverse : ∀ u a x b, f u (f u a x b) x (f x b u a)=a := by decide
theorem causal : ∀ u a x b, f u a x b≠a → u=x := by decide
theorem fresh : ∀ u a b, a≠u → f u a u b=u → b≠u ∧ f u b u a≠u := by decide
theorem second : f 0 1 0 3=0 ∧ f 0 (f 0 1 0 3) 0 1=3 := by decide
#print axioms diagonal
#print axioms selfInverse
#print axioms left
#print axioms right
#print axioms blank
#print axioms noDouble
#print axioms reverse
#print axioms causal
#print axioms fresh
#print axioms second
end ReturnHome23.Encounter
