module

public import OrbitSign

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# The cost of changing the one-sided requests

Two contrasts. The original logical reflections applied freely to
a single operand can reverse a pending sign in four calls. The
new one-step rotations have a connected relative cycle. They leave
no exact sign invariant under all pending revisions.
-/
namespace ActionCost
open OrbitSign
abbrev Vec := Int × Int × Int × Int
def X (u : Vec) : Vec := (u.2.2.1,u.2.2.2,u.1,u.2.1)
def Z (u : Vec) : Vec := (u.1,u.2.1,-u.2.2.1,-u.2.2.2)
def neg (u : Vec) : Vec := (-u.1,-u.2.1,-u.2.2.1,-u.2.2.2)
def J (u : Vec) : Vec := (-u.2.1,u.1,-u.2.2.2,u.2.2.1)
def dot (u v : Vec) :=
  u.1*v.1 + u.2.1*v.2.1 + u.2.2.1*v.2.2.1 + u.2.2.2*v.2.2.2

theorem alternate (u : Vec) :
    X (Z (X (Z u))) = neg u ∧ Z (X (Z (X u))) = neg u := by
  simp [X,Z,neg]

theorem reverse (u v : Vec) :
    dot (J (neg u)) v = -dot (J u) v ∧ dot (J u) (neg v) = -dot (J u) v ∧
    dot (neg u) v = -dot u v ∧ dot u (neg v) = -dot u v := by
  simp only [J,neg,dot,Int.neg_mul,Int.mul_neg,Int.neg_neg]
  omega

/-- Four consecutive revisions, all four alternating one-sided
words out of 4^4, then a use. Each eligible offer uses with
probability 2/5, otherwise one of four independent edits. -/
theorem obstruction :
    (10:Nat)^9 * (3^4*4*2) > 154472 * (5^5 * 4^4) := by decide

theorem across {m : Int} (positive : 0 < m) (x : Pair) (p : x.u ≠ x.v) :
    h m (revise m x) = -h m x ∧ h m x ≠ 0 := by
  have a := pm m x.d
  simp [revise,h,p,antipode positive]
  split <;> omega

theorem walk {T : Type} (f : Int → T) (constant : ∀ i, f (i+1) = f i)
    (i : Int) (n : Nat) : f (i+n) = f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.natCast_succ,← Int.add_assoc,constant,ih]

theorem no_protected_sign {T : Type} (f : Int → T)
    (stable : ∀ i, f (i+1) = f i) (i j : Int) : f i = f j := by
  by_cases w : i ≤ j
  · have a := walk f stable i (j-i).toNat
    rw [show i+((j-i).toNat:Int)=j by omega] at a
    exact a.symm
  · have a := walk f stable j (i-j).toNat
    rw [show j+((i-j).toNat:Int)=i by omega] at a
    exact a

/-- Folding a reflection at each dial use removes the actor, the
logical request and both plane signs modulo m. A revision remains
a signed unit move in the folded coordinate. -/
def index (m : Int) (x : Pair) :=
  if x.u == x.v then x.d % m else (m-1-x.d)%m

theorem same_index (m : Int) (s : Bool) (x : Pair) :
    index m (use m s x) = index m x := by
  have add (z : Int) : (z+m)%m=z%m := Int.add_emod_right _ _
  have sub (z : Int) : (z-m)%m=z%m := by simpa only [Int.sub_add_cancel] using
    (Int.add_emod_right (a := z-m) (b := m)).symm
  rcases x with ⟨u,v,d⟩
  cases u <;> cases v <;> cases s <;>
    simp [index,use,Int.sub_sub_self,show m-1-(d+m)=m-1-d-m by omega,
      show m-1-(d-m)=m-1-d+m by omega,
      show m-1-(m-1-d-m)=d+m by omega, show m-1-(m-1-d+m)=d-m by omega,add,sub]

theorem edit_index (m k : Int) (x : Pair) :
    index m (revise k x) = (index m x + (if x.u == x.v then k else -k)) % m := by
  simp only [index,revise]
  split <;> rw [Int.emod_add_emod] <;> congr 1 <;> omega

end ActionCost
