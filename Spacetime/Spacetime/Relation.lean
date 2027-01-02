module

public import Spacetime.Symmetry

@[expose] public section

/-! Local rigidity of a change on the four-label alphabet.
    No global function or inverse is assumed. -/
namespace Closure.Anonymous.Relation
abbrev A := Fin 4
abbrev X := T A
def xs : List A := [0,1,2,3]
def perm (k : A) (x : X) : X :=
  if k = 0 then x else if k = 1 then flip23 x else
  if k = 2 then (x.2.2,x.2.1,x.1) else (x.2.1,x.1,x.2.2)
def op (i j k : A) (x : X) := rename (tau i j) (perm k x)
def respect (x y : X) : Bool :=
  xs.all fun k => xs.all fun i => xs.all fun j =>
    op i j k x != x || op i j k y == y
def apart (x : X) : Bool := x.1 != x.2.1 || x.1 != x.2.2
def possible (x y : X) : Bool := x != y && apart y && respect x y
def expected (x y : X) : Bool := x != y && y == scatter x
def all3 (f : X → Bool) : Bool :=
  xs.all fun a => xs.all fun b => xs.all fun c => f (a,b,c)
def check (x : X) : Bool := all3 (fun y => possible x y == expected x y)
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
theorem certificate : all3 check = true := by decide +kernel

theorem listed (a : A) : a ∈ xs := by
  have h : ∀ b : Fin 4, b ∈ xs := by decide
  exact h a

theorem specialize3 {f : X → Bool} (h : all3 f = true) (x : X) : f x = true := by
  obtain ⟨a,b,c⟩ := x
  simp only [all3,List.all_eq_true] at h
  exact h a (listed _) b (listed _) c (listed _)

theorem rigidity (x y : X) : possible x y = true ↔ x ≠ y ∧ y = scatter x := by
  have e := specialize3 (specialize3 certificate x) y
  simpa [expected] using (show possible x y = true ↔ expected x y = true from
    (by rw [eq_of_beq e]))

theorem reverse {x y : X} (a : possible x y = true) : possible y x = true := by
  obtain ⟨ne,rfl⟩ := (rigidity x y).mp a
  exact (rigidity _ _).mpr ⟨Ne.symm ne,(scatter_sym.undo x).symm⟩

theorem unique {R : X → X → Prop} (h : ∀ x y, R x y → possible x y = true)
    {x y z : X} (a : R x y) (b : R x z) : y = z :=
  ((rigidity _ _).mp (h _ _ a)).2.trans ((rigidity _ _).mp (h _ _ b)).2.symm

#print axioms rigidity
#print axioms reverse
#print axioms unique
end Closure.Anonymous.Relation
