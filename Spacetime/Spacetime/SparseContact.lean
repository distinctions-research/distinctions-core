module

public import Std

@[expose] public section

/-!
The finite algebra of conversion tests. M need only be an additive
group with integer multiplication. For instance M can represent blocks of
operators on a common probe or outgoing mark vectors. The delivery argument
in Conversion.md supplies equality on allowed edges. A second version uses
occupation and rotated tests with vanishing off-diagonal blocks.
-/

namespace SparseContact

open Lean.Grind

variable {X M : Type} [IntModule M]

/-- Conversions may be chained. Edge includes the reverse of a permitted step. -/
inductive Path (Edge : X → X → Prop) : X → X → Prop where
  | here (x) : Path Edge x x
  | step {x y z} : Edge x y → Path Edge y z → Path Edge x z

def Order (K : X → X → M) : Prop :=
  ∀ x y, x ≠ y → K x y = 0

/-- Twice the minus-plus matrix element on the designated conversion. -/
def Signs (K : X → X → M) (Edge : X → X → Prop) : Prop :=
  ∀ x y, Edge x y → K x x + K x y - (K y x + K y y) = 0

theorem path_diag {K : X → X → M} {Edge : X → X → Prop}
    (ord : Order K) (rot : Signs K Edge) {x z : X} (p : Path Edge x z) :
    K x x = K z z := by
  induction p with
  | here => rfl
  | @step x y z h _ ih =>
    apply Eq.trans _ ih
    by_cases e : x = y
    · rw [e]
    have r := rot x y h
    rw [ord x y e, ord y x (Ne.symm e)] at r
    grind

/-- In the four fillings of two unit ports against a common background, each
term omits at least one port. L,R can depend arbitrarily on that background. -/
def Ports (E : X → Nat) (K : X → X → M) (n : Nat) : Prop :=
  ∃ x y z w : X, E x = n ∧ E y = n+1 ∧ E z = n+1 ∧ E w = n+2 ∧
    ∃ l₀ l₁ r₀ r₁ : M, K x x = l₀ + r₀ ∧ K y y = l₁ + r₀ ∧
      K z z = l₀ + r₁ ∧ K w w = l₁ + r₁

theorem second {K : X → X → M} {E : X → Nat} {A : Nat → M} {k : Nat}
    (locality : Ports E K k) (rep : ∀ x, K x x = A (E x)) :
    A (k+2) - A (k+1) = A (k+1) - A k := by
  obtain ⟨x,y,z,w,ex,ey,ez,ew,l₀,l₁,r₀,r₁,hx,hy,hz,hw⟩ := locality
  rw [rep, ex] at hx
  rw [rep, ey] at hy
  rw [rep, ez] at hz
  rw [rep, ew] at hw
  grind

theorem affine {N : Nat} {A : Nat → M}
    (h : ∀ k, k+2 ≤ N → A (k+2) - A (k+1) = A (k+1) - A k)
    (j : Nat) (hj : j ≤ N) : A j = A 0 + j • (A 1 - A 0) := by
  have slope : ∀ k, k+1 ≤ N → A (k+1) - A k = A 1 - A 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => exact (h k hk).trans (ih (by omega))
  induction j with
  | zero => rw [NatModule.zero_nsmul, AddCommMonoid.add_zero]
  | succ j ih =>
    have p := slope j hj
    have q := ih (by omega)
    rw [NatModule.add_one_nsmul]
    grind

/-- The moving delivery test supplies edgewise identities for a probe column.
This theorem neither assumes an additive weight nor tests rotated signs. -/
theorem column {R : X → M} {Edge : X → X → Prop}
    (E : X → Nat) (bank : Nat → X) (N : Nat)
    (bounded : ∀ x, E x ≤ N)
    (access : ∀ x, Path Edge x (bank (E x)))
    (delivery : ∀ x y, Edge x y → R x = R y)
    (separated : ∀ k, k+2 ≤ N → Ports E (fun x _ => R x) k) :
    ∃ C D : M, ∀ x, R x = C + E x • D := by
  have along : ∀ x y, Path Edge x y → R x = R y := by
    intro x y p
    induction p with
    | here => rfl
    | step h _ ih => exact (delivery _ _ h).trans ih
  let A (j : Nat) := R (bank j)
  have rep : ∀ x, R x = A (E x) := fun x => along _ _ (access x)
  refine ⟨A 0,A 1 - A 0,fun x => ?_⟩
  exact (rep x).trans (affine (fun k hk => second (separated k hk) rep) _ (bounded x))

/-- The whole contact on the tested sector, including off-diagonal blocks. -/
theorem universal [DecidableEq X] {K : X → X → M} {Edge : X → X → Prop}
    (E : X → Nat) (bank : Nat → X) (N : Nat)
    (bounded : ∀ x, E x ≤ N)
    (access : ∀ x, Path Edge x (bank (E x)))
    (ord : Order K) (rot : Signs K Edge)
    (separated : ∀ k, k+2 ≤ N → Ports E K k) :
    ∃ C D : M, ∀ x y, K x y = if x = y then C + E x • D else 0 := by
  let A (j : Nat) := K (bank j) (bank j)
  have rep : ∀ x, K x x = A (E x) := fun x => path_diag ord rot (access x)
  refine ⟨A 0,A 1 - A 0,?_⟩
  intro x y
  split
  · subst y
    exact (rep x).trans (affine (fun k hk => second (separated k hk) rep) _ (bounded x))
  · exact ord x y (by assumption)

#print axioms SparseContact.column
#print axioms SparseContact.universal

end SparseContact
