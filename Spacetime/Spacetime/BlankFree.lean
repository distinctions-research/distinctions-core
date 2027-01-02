module

public import Std

@[expose] public section

namespace BlankFree

abbrev Job := Bool × Bool × Bool × Bool
def mix (x y z : Bool) : Bool := !(x == y && y == z)
def A : Job → Job
  | (x,y,u,v) => if mix x y u then (!x,!y,!u,v) else (x,y,u,v)
def B : Job → Job
  | (x,y,u,v) => if mix x u v then (!x,y,!u,!v) else (x,y,u,v)
def C : Job → Job
  | (x,y,u,v) => if mix y u v then (x,!y,!u,!v) else (x,y,u,v)
def block (j : Job) := C (A (B (A j)))
def compiled (j : Job) := B (A (block (block (block j))))
theorem fullSwap (x y u v : Bool) : compiled (x,y,u,v) = (y,x,u,v) := by
  cases x <;> cases y <;> cases u <;> cases v <;> decide

def diffs (p q r : Bool) := (xor p r, xor q r)
theorem threeHolderParity (p q r t : Bool) :
    diffs (xor p t) (xor q t) (xor r t) = diffs p q r := by
  cases p <;> cases q <;> cases r <;> cases t <;> decide
theorem swapViolates : diffs true false false ≠ diffs false true false := by decide
#print axioms fullSwap
#print axioms threeHolderParity
#print axioms swapViolates
end BlankFree
