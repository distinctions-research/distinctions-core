module

public import Std

@[expose] public section

/-! Binary network transport. V can be Fin n for any n. -/
namespace G23

structure Graph (V : Type) where
  edge : V → V → Bool
  loopless : ∀ i, edge i i = false
  symmetric : ∀ i j, edge i j = edge j i

abbrev State (V : Type) := V → Bool × Bool

variable {V : Type} [DecidableEq V] (G : Graph V)

/-- A step at i flips its first bit and conditionally flips neighboring second bits. -/
def T (i : V) (s : State V) : State V := fun k =>
  (if k = i then !(s k).1 else (s k).1, (s k).2 ^^ (G.edge i k && (s k).1))

/-- A fixed mask on second bits. -/
def mask (m : V → Bool) (s : State V) : State V := fun k =>
  ((s k).1, (s k).2 ^^ m k)

/-- Toggle both endpoints, counting repetitions modulo two. -/
def pair (i j : V) := mask (fun k => decide (k = i) ^^ decide (k = j))

theorem involution (i : V) (s : State V) : T G i (T G i s) = s := by
  funext k
  by_cases h : k = i
  · subst k
    simp [T, G.loopless]
  · simp [T, h]

theorem central (i : V) (s : State V) (m : V → Bool) :
    T G i (mask m s) = mask m (T G i s) := by
  funext k
  simp only [T, mask]
  rw [Bool.xor_right_comm]

theorem square (i j : V) (h : i ≠ j) (s : State V) :
    T G j (T G i (T G j (T G i s))) = if G.edge i j then pair i j s else s := by
  funext k
  cases e : G.edge i j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    by_cases hki : k = i
  all_goals try
    subst k
    simp [pair, mask, T, G.loopless, G.symmetric j i, e, h]
    <;> cases (s i).1 <;> cases (s i).2 <;> decide
  all_goals by_cases hkj : k = j
  all_goals try
    subst k
    simp [pair, mask, T, G.loopless, e, Ne.symm h]
    <;> cases (s j).1 <;> cases (s j).2 <;> decide
  all_goals
    simp [pair, mask, T, hki, hkj]
    <;> cases G.edge i k <;> cases G.edge j k <;> rcases (s k) with ⟨a,b⟩ <;> cases a <;> cases b <;> decide

theorem chain (i j k : V) (s : State V) :
    pair j k (pair i j s) = pair i k s := by
  funext v
  unfold pair mask
  simp only [Prod.mk.injEq, true_and]
  cases decide (v = i) <;> cases decide (v = j) <;> cases decide (v = k) <;>
    cases (s v).2 <;> decide

/-- A path with exactly m edges from its first argument to its second. -/
inductive Path : V → V → Nat → Prop where
  | here (i : V) : Path i i 0
  | step {i j k : V} {m : Nat} :
      Path i j m → G.edge j k = true → Path i k (m+1)

def run (s : State V) (w : List V) : State V := w.foldl (fun t k => T G k t) s

/-- The same word works for all inputs, even when the path repeats vertices. -/
theorem along {i k : V} {m : Nat} (h : Path G i k m) :
    ∃ w : List V, w.length = 4*m ∧ ∀ s : State V, run G s w = pair i k s := by
  induction h with
  | here =>
    refine ⟨[], rfl, ?_⟩
    intro s
    funext v
    simp [run, pair, mask]
  | @step j k m _ e ih =>
    obtain ⟨w, hw, action⟩ := ih
    have hjk : j ≠ k := by
      intro h
      subst j
      simp [G.loopless] at e
    refine ⟨w ++ [j,k,j,k], ?_, ?_⟩
    · simp [hw, Nat.mul_add]
    · intro s
      unfold run
      rw [List.foldl_append]
      change T G k (T G j (T G k (T G j (run G s w)))) = _
      rw [square G j k hjk, ite_eq_left e, action, chain]

#print axioms involution
#print axioms central
#print axioms square
#print axioms chain
#print axioms along
end G23
