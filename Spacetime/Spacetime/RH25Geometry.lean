module

public import Std

@[expose] public section

/- Finite checks for the occupied collision rules. No analytic theorem is formalized. -/
namespace ReturnHome25.Geometry
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
abbrev D := Bool × Bool
def add (x y : D) : D := (x.1 != y.1, x.2 != y.2)
infixl:65 " +₄ " => add
def w (x : D) : D := (x.2, x.1 != x.2)
def w2 (x : D) := w (w x)
def mix (u a : D) := w u +₄ w2 a
def turn (i c t : D) := i +₄ c +₄ t

theorem mix_inv (u a : D) : mix (mix u a) (mix a u) = u := by
  rcases u with ⟨x,y⟩; rcases a with ⟨z,t⟩
  cases x <;> cases y <;> cases z <;> cases t <;> decide

theorem move (i c s : D) :
    turn i c (mix c s) = i +₄ w2 (c +₄ s) := by
  rcases i with ⟨a,b⟩; rcases c with ⟨x,y⟩; rcases s with ⟨z,t⟩
  cases a <;> cases b <;> cases x <;> cases y <;> cases z <;> cases t <;> decide

theorem recordN (c s : D) : mix s c = c +₄ w2 (c +₄ mix c s) := by
  rcases c with ⟨x,y⟩; rcases s with ⟨z,t⟩
  cases x <;> cases y <;> cases z <;> cases t <;> decide

theorem foldN (i j k : D) :
    k +₄ w2 (i +₄ k +₄ w2 (i +₄ j)) = i +₄ w (j +₄ k) := by
  rcases i with ⟨a,b⟩; rcases j with ⟨x,y⟩; rcases k with ⟨z,t⟩
  cases a <;> cases b <;> cases x <;> cases y <;> cases z <;> cases t <;> decide

theorem foldN_same (i j k : D) : i +₄ w (j +₄ k) = i ↔ j=k := by
  rcases i with ⟨a,b⟩; rcases j with ⟨x,y⟩; rcases k with ⟨z,t⟩
  cases a <;> cases b <;> cases x <;> cases y <;> cases z <;> cases t <;> decide

abbrev B := Bool × Bool × Bool × Bool × Bool
def m (i u v a b : Bool) : B :=
  let c := u != v
  let U := u != a
  let V := (v != b) != i
  let A := a != c
  ((i != c) != (U != V), U, V, A, A != i)
def back (t : B) : B :=
  let (j,U,V,A,B') := t
  let i := A != B'
  let c := ((U != V) != i) != j
  let a := A != c
  let b := j != a
  (i,U != a,(V != b) != i,a,b)

theorem inverseM : ∀ i u v a b, back (m i u v a b) = (i,u,v,a,b) := by decide
theorem balanceM : ∀ i u v a b,
    let (j,_,_,A,B') := m i u v a b
    j = (a != b) ∧ (A != B') = i := by decide

#print axioms mix_inv
#print axioms move
#print axioms recordN
#print axioms foldN
#print axioms foldN_same
#print axioms inverseM
#print axioms balanceM
end ReturnHome25.Geometry
