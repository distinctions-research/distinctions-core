module

public import Distinctions.Observer.WitnessGasJunction
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Exact two-reader recovery under split access

The target need only be injective in one argument at a time, as happens
for addition of two vectors. The writer sees both inputs and publishes
one of k symbols. On failure the two readers may disagree.
-/
namespace Distinctions.Observer.WitnessGas.Split

variable {m n k : Nat} {W : Type}

structure Scheme (m n k : Nat) (W : Type) where
  signal : Fin m → Fin n → Fin k
  left : Fin m → Fin k → W
  right : Fin n → Fin k → W

def Pass (f : Fin m → Fin n → W) (s : Scheme m n k W) (p : Fin m × Fin n) : Prop :=
  let c := s.signal p.1 p.2
  s.left p.1 c = f p.1 p.2 ∧ s.right p.2 c = f p.1 p.2

open scoped Classical in
noncomputable def successes (f : Fin m → Fin n → W) (s : Scheme m n k W) :=
  Fintype.card {p // Pass f s p}

theorem bound (f : Fin m → Fin n → W) (rows : ∀ i, Function.Injective (f i))
    (s : Scheme m n k W) : successes f s ≤ m * min k n := by
  classical
  let E := {p // Pass f s p}
  let encode (t : E) := (t.val.1, s.signal t.val.1 t.val.2)
  have inj : Function.Injective encode := by
    rintro ⟨⟨i,j⟩,u⟩ ⟨⟨l,r⟩,v⟩ h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    change i = l at a
    change s.signal i j = s.signal l r at b
    subst l
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change j = r
    have p : s.left i (s.signal i j) = f i j := u.1
    have q : s.left i (s.signal i r) = f i r := v.1
    rw [b] at p
    exact rows i (p.symm.trans q)
  have c := Fintype.card_le_of_injective _ inj
  have d := Fintype.card_le_of_injective (fun t : E => t.val) Subtype.val_injective
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at c d
  unfold successes
  by_cases e : k ≤ n
  · rw [Nat.min_eq_left e]
    exact c
  rw [Nat.min_eq_right (by omega)]
  exact d

variable [NeZero m] [NeZero n] [NeZero k]

/-- Color each successful edge by the difference of its two endpoint
indices modulo the longer side. Readers translate in opposite directions. -/
theorem optimum (f : Fin m → Fin n → W) (rows : ∀ i, Function.Injective (f i))
    (h : m ≤ n) : ∃ s : Scheme m n k W, successes f s = m * min k n := by
  classical
  haveI : NeZero (min k n) := ⟨by
    have := NeZero.ne k
    have := NeZero.ne n
    omega⟩
  let u : Fin m → Fin n := Fin.castLE h
  let v : Fin (min k n) → Fin n := Fin.castLE (Nat.min_le_right _ _)
  let w : Fin (min k n) → Fin k := Fin.castLE (Nat.min_le_left _ _)
  have hu : Function.Injective u := fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)
  have hv : Function.Injective v := fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)
  have hw : Function.Injective w := fun _ _ e => Fin.ext (congrArg (@Fin.val k) e)
  let s : Scheme m n k W := {
    signal := fun i j => w (Function.invFun v (j-u i))
    left := fun i c => f i (v (Function.invFun w c) + u i)
    right := fun j c => f (Function.invFun u (j-v (Function.invFun w c))) j }
  have win (i : Fin m) (r : Fin (min k n)) : Pass f s (i,v r + u i) := by
    simp only [Pass,s,add_sub_cancel_right,Function.leftInverse_invFun hv _,
      Function.leftInverse_invFun hw _,add_sub_cancel_left, Function.leftInverse_invFun hu _]
    simp
  refine ⟨s,Nat.le_antisymm (bound f rows s) ?_⟩
  let edge (p : Fin m × Fin (min k n)) : {q // Pass f s q} :=
    ⟨(p.1,v p.2 + u p.1),win _ _⟩
  have inj : Function.Injective edge := by
    rintro ⟨i,r⟩ ⟨j,l⟩ e
    have h₁ : i = j := congrArg (fun t => t.val.1) e
    subst j
    have h₂ : v r + u i = v l + u i := congrArg (fun t => t.val.2) e
    exact Prod.ext rfl (hv (add_right_cancel h₂))
  have count := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at count
  exact count

end Distinctions.Observer.WitnessGas.Split
