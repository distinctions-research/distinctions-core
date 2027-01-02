module

public import Spacetime.Trigger

@[expose] public section

namespace Next.Five
/- Masks encode subsets of five sites in little-endian order.
Fire computes the binary F. The tests below never quotient away a
change to a color unless the full equality state actually agrees. -/
def triples : List Nat := [7,11,13,14,19,21,22,25,26,28]
def fire (x s : Nat) : Nat :=
  if (x &&& s) = 0 ∨ (x &&& s) = s then x else x ^^^ s
def allow (x s t : Nat) : Bool :=
  let y := fire x s
  let z := fire y t
  x != y && y != z && fire x t == x && fire z s == z
def initial (x : Nat) : List Nat :=
  (triples.filter (fun s => fire x s != x)).map (fire x)
def options (x y : Nat) : List Nat :=
  (triples.filter (fun t => allow x (x ^^^ y) t)).map (fire y)
def base : List Nat := [1,20,2,9,4,18]
def walk : List Nat := base ++ [8,5,16,10]
def valid : List Nat → Bool
  | x::y::z::tail => (options x y).contains z && valid (y::z::tail)
  | _ => true
def swapAD (x : Nat) : Nat :=
  (x &&& 22) ||| ((x &&& 1) <<< 3) ||| ((x &&& 8) >>> 3)

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
theorem launch :
    initial 1 = [6,10,12,18,20,24] ∧
    options 1 20 = [2,8] ∧ options 20 2 = [9] ∧
    options 2 9 = [4,16] ∧ options 9 4 = [18] ∧
    options 4 18 = [1,8] ∧ options 18 8 = [5] ∧ options 18 1 = [12] := by
  decide +kernel
theorem two_sided : valid (walk ++ walk.take 2) = true ∧
    valid (walk.reverse ++ walk.reverse.take 2) = true := by decide +kernel
theorem obstruction (f : List Nat → Nat)
    (symmetry : ∀ w, f (w.map swapAD) = swapAD (f w)) :
    f base.tail ∉ options 4 18 := by
  have h := symmetry base.tail
  have fix : base.tail.map swapAD = base.tail := by decide +kernel
  rw [fix] at h
  have opts : options 4 18 = [1,8] := by decide +kernel
  rw [opts]
  intro e
  simp only [List.mem_cons,List.not_mem_nil, or_false] at e
  rcases e with e|e <;> rw [e] at h <;> revert h <;> decide

structure Order (I : Type) where
  a : I
  b : I
  c : I
  d : I
  e : I
variable {I : Type}
def fresh (q : Order I) : Order I := ⟨q.b,q.c,q.d,q.e,q.a⟩
def early (q : Order I) : Order I := ⟨q.b,q.c,q.a,q.e,q.d⟩
theorem period (q : Order I) : fresh (fresh (fresh (fresh (fresh q)))) = q ∧
    (early (early (early q))).a = q.a ∧
    early (early (early (early (early (early q))))) = q := by
  exact ⟨rfl,rfl,rfl⟩
#print axioms launch
#print axioms two_sided
#print axioms obstruction
#print axioms period
end Next.Five
