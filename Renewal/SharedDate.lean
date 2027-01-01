module

public import Std

@[expose] public section
namespace DateCheck
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
/- Four binary components. Conservative local switching. -/
abbrev W := Bool × Bool × Bool × Bool
def add (a b : W) : W :=
  (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2.1 b.2.2.1, xor a.2.2.2 b.2.2.2)
def p (a : W) := xor (xor a.1 a.2.1) (xor a.2.2.1 a.2.2.2)
def go (e : W) : Bool :=
  p e || e == (true,true,false,false) || e == (true,false,true,false)
   || e == (true,false,false,true)
def f (e : W) := if go e then e else (false,false,false,false)

theorem passes : ∀ e : W, p (f e) = p e := by
  intro ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem cancel : ∀ a b : W, add (add a b) b = a := by
  intro ⟨a,b,c,d⟩ ⟨i,j,k,l⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases i <;> cases j <;> cases k <;> cases l <;> decide
theorem linear : ∀ a b : W, p (add a b) = xor (p a) (p b) := by
  intro ⟨a,b,c,d⟩ ⟨i,j,k,l⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases i <;> cases j <;> cases k <;> cases l <;> decide
theorem moves : ∀ a b : W,
    add a (f (add a b)) = (if go (add a b) then b else a) := by
  intro ⟨a,b,c,d⟩ ⟨i,j,k,l⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases i <;> cases j <;> cases k <;> cases l <;> decide

def repair (l m r : W) := add m (f (add l r))
theorem reverse (l m r : W) : repair l (repair l m r) r = m := by
  unfold repair
  exact cancel _ _
theorem shift (l m r : W) :
    p (repair l m r) = xor (p m) (xor (p l) (p r)) := by
  unfold repair
  rw [linear, passes, linear]

-- Binary forest inversion along an arbitrary path.
def reconstruct (x : Bool) : List Bool → List Bool
| [] => []
| e::es => (xor x e) :: reconstruct (xor x e) es
def differences (x : Bool) : List Bool → List Bool
| [] => []
| y::ys => (xor x y) :: differences y ys
theorem inv (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> decide
theorem left (x : Bool) (es : List Bool) :
    differences x (reconstruct x es) = es := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih => simp only [reconstruct,differences,inv,ih]
theorem right (x : Bool) (ys : List Bool) :
    reconstruct x (differences x ys) = ys := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [reconstruct,differences,inv,ih]
end DateCheck
