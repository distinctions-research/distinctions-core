module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Integrating a commuting frame

Given six local steps on framed vertices, opposite steps cancel and
the three axes commute. Their integer powers develop the ordinary
cubic lattice into the graph. Local bijectivity and connectedness
give a covering map. Different lattice points may have the same image.
-/

namespace Turns

/-- An axis and a choice of its positive or negative direction. -/
abbrev Dir := Fin 3 × Bool

def rev (i : Dir) : Dir := (i.1, !i.2)

def delta (i : Dir) : Fin 3 → ℤ :=
  fun k => if k = i.1 then (if i.2 then 1 else -1) else 0

/-- A surjection from the cubic lattice inducing a bijection on each
neighbor set. The lattice neighbors of x are the six points x + delta i. -/
def GridCover {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ f : (Fin 3 → ℤ) → V, Function.Surjective f ∧ ∀ x,
    Function.Injective (fun i : Dir => f (x + delta i)) ∧
    ∀ v, G.Adj (f x) v ↔ ∃ i : Dir, f (x + delta i) = v

/-- Integrate local steps on frames `W`. Their projection `p` need not be
injective and we need no prior choice of axes on the graph itself. -/
theorem of_steps {V W : Type*} (G : SimpleGraph V) (hc : G.Connected)
    (p : W → V) (s : Dir → W → W) (w : W)
    (inv : ∀ i a, s (rev i) (s i a) = a)
    (comm : ∀ i j a, s i (s j a) = s j (s i a))
    (inj : ∀ a, Function.Injective (fun i => p (s i a)))
    (sur : ∀ a v, G.Adj (p a) v ↔ ∃ i, p (s i a) = v) : GridCover G := by
  let T (i : Dir) : Equiv.Perm W :=
    ⟨s i, s (rev i), inv i, by
      intro a
      simpa [rev] using inv (rev i) a⟩
  have tc (i j : Dir) : Commute (T i) (T j) :=
    Equiv.Perm.ext (comm i j)
  let run (k : Fin 3) (z : ℤ) (a : W) := (T (k,true) ^ z) a
  have slide (k : Fin 3) (z : ℤ) (i : Dir) (a : W) :
      run k z (s i a) = s i (run k z a) :=
    congrArg (fun e : Equiv.Perm W => e a) ((tc (k,true) i).zpow_left z).eq
  have advance (k : Fin 3) (b : Bool) (z : ℤ) (a : W) :
      run k (z + if b then 1 else -1) a = s (k,b) (run k z a) := by
    unfold run
    rw [Int.add_comm, zpow_add, Equiv.Perm.mul_apply]
    cases b
    · rw [ite_eq_right (by decide : ¬ false = true), zpow_neg_one]
      rfl
    · rw [ite_eq_left rfl, zpow_one]
      rfl
  let L (x : Fin 3 → ℤ) := run 0 (x 0) (run 1 (x 1) (run 2 (x 2) w))
  have step (x : Fin 3 → ℤ) (i : Dir) : L (x + delta i) = s i (L x) := by
    obtain ⟨k,b⟩ := i
    fin_cases k <;> simp [L, delta, advance, slide]
  let f (x : Fin 3 → ℤ) := p (L x)
  have localEq (x : Fin 3 → ℤ) (i : Dir) : f (x + delta i) = p (s i (L x)) :=
    congrArg p (step x i)
  have nbr (x : Fin 3 → ℤ) (v : V) :
      G.Adj (f x) v ↔ ∃ i : Dir, f (x + delta i) = v := by
    simp only [localEq]
    exact sur _ _
  refine ⟨f, ?_, fun x => ⟨?_, nbr x⟩⟩
  · intro v
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hc.preconnected (f 0) v)
    induction path with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih =>
      obtain ⟨x, rfl⟩ := ih
      obtain ⟨i, hi⟩ := (nbr x _).mp h
      exact ⟨x + delta i, hi⟩
  · intro i j h
    exact inj (L x) ((localEq x i).symm.trans (h.trans (localEq x j)))

end Turns

#print axioms Turns.of_steps
