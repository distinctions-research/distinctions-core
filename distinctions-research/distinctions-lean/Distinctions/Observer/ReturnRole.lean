module

public import Std

@[expose] public section

/-!
Binary orientations on a path. A local comparison has parent role x, child
role y, fixed link sign a and a scalar latch l. The parent and link remain
unchanged. We write false for zero and true for one.

This file checks the local interaction and the two solutions of a nonempty
path. It makes no assertion about optimal probabilities or circuit depth.
-/
namespace Distinctions.Observer.ReturnRole

def mismatch (x y a : Bool) : Bool := (x ^^ y) ^^ a

def step (x a : Bool) (s : Bool × Bool) : Bool × Bool :=
  ((x ^^ a) ^^ s.2, mismatch x s.1 a)

theorem involution (x y a l : Bool) :
    step x a (step x a (y,l)) = (y,l) := by
  cases x <;> cases y <;> cases a <;> cases l <;> rfl

theorem exchange (x y a l : Bool) :
    mismatch x (step x a (y,l)).1 a = l ∧
    (step x a (y,l)).2 = mismatch x y a := by
  cases x <;> cases y <;> cases a <;> cases l <;> exact ⟨rfl,rfl⟩

theorem clean_latch (x y a : Bool) :
    (x ^^ (step x a (y,false)).1) = a := by
  cases x <;> cases y <;> cases a <;> rfl

/-- u and v independently rename the two roles. The latch is invariant. -/
theorem covariance (x y a l u v : Bool) :
    step (x ^^ u) ((a ^^ u) ^^ v) (y ^^ v,l) =
      ((step x a (y,l)).1 ^^ v, (step x a (y,l)).2) := by
  cases x <;> cases y <;> cases a <;> cases l <;> cases u <;> cases v <;> rfl

theorem reversal (x y a l : Bool) :
    step (!x) a (!y,l) = (!(step x a (y,l)).1, (step x a (y,l)).2) := by
  cases x <;> cases y <;> cases a <;> cases l <;> rfl

/-- A path with m edges has vertices 0 through m. -/
def Fits (m : Nat) (a x : Nat → Bool) : Prop :=
  ∀ i, i < m → (x i ^^ x (i+1)) = a i

def follow (a : Nat → Bool) (root : Bool) : Nat → Bool
  | 0 => root
  | i+1 => follow a root i ^^ a i

private theorem cancel (x y : Bool) : (x ^^ (x ^^ y)) = y := by
  cases x <;> cases y <;> rfl

theorem exists_for_each_root (m : Nat) (a : Nat → Bool) (r : Bool) :
    follow a r 0 = r ∧ Fits m a (follow a r) := by
  refine ⟨rfl, ?_⟩
  intro i _
  exact cancel (follow a r i) (a i)

private theorem edge_difference (x y z w : Bool) (h : (x ^^ y) = (z ^^ w)) :
    (y ^^ w) = (x ^^ z) := by
  cases x <;> cases y <;> cases z <;> cases w <;> first | rfl | cases h

theorem unique_up_to_global_flip {m : Nat} {a x y : Nat → Bool}
    (hx : Fits m a x) (hy : Fits m a y) (i : Nat) (hi : i ≤ m) :
    (x i ^^ y i) = (x 0 ^^ y 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : (x i ^^ x (i+1)) = (y i ^^ y (i+1)) :=
      (hx i hi).trans (hy i hi).symm
    exact (edge_difference _ _ _ _ h).trans (ih (Nat.le_of_succ_le hi))

end Distinctions.Observer.ReturnRole
