module

public import CollisionReadout
public import CollisionCones
public import CollisionFold

@[expose] public section

/-!
# Compressing a record and recovering the sign

These are exact statements about two strings. The physical reading is a
finite register in a coherent superposition of two basis strings, acted
on by reversible basis permutations without additional relative phases.
The chronological lower bound uses only pairwise local invertibility.
-/

namespace Collision

open Readout Cones

abbrev Pair := Bool → Int → Bool

def Branch (x : Pair) : Test :=
  fun a => branch a (x false) ≠ branch a (x true)

def Phase (x : Pair) : Test :=
  fun a => doubled a (x false) (x true) .plus ≠ doubled a (x false) (x true) .minus

theorem incompatible (x : Pair) : Incompatible (Branch x) (Phase x) := by
  intro a b ha hb
  obtain ⟨i,hi,h⟩ := branches_differ_iff.mp ha
  have orth : x false ≠ x true := fun eq => h (congrFun eq i)
  have off := (signs_differ_iff orth).mp hb
  exact ⟨i,hi,Classical.byContradiction fun o => h (off i o)⟩

/-- Only the inverse on the two trajectories is needed. -/
def Undoable (p : Nat → Layer) (x : Nat → Pair) : Prop :=
  ∀ s i, ∃ undo : Bool → Bool → Bool, ∀ b,
    x s b i = undo (x (s+1) b i) (x (s+1) b ((p s).mate i))

theorem preserve (p : Nat → Layer) (x : Nat → Pair) (undo : Undoable p x) :
    Preserves p (fun s => Branch (x s)) := by
  intro s a works
  obtain ⟨i,ha,old⟩ := branches_differ_iff.mp works
  apply branches_differ_iff.mpr
  by_cases same : x (s+1) false i = x (s+1) true i
  · refine ⟨(p s).mate i, Or.inr ?_, ?_⟩
    · rwa [(p s).mutualPair]
    · obtain ⟨f,hf⟩ := undo s i
      intro both
      apply old
      rw [hf false, hf true, same, both]
  · exact ⟨i,Or.inl ha,same⟩

/-- If the sign test fits in k sites, the detector size and time must
satisfy n ≤ 2kt. The chosen sites may be far apart. -/
theorem price (p : Nat → Layer) (x : Nat → Pair) (undo : Undoable p x)
    (n s k : Nat) (hn : 0 < n) (hs : 0 < s)
    (start : ∀ i : Nat, i < n → x 0 false i ≠ x 0 true i)
    (a : Region) (works : Phase (x s) a) (points : Nat → Int)
    (cover : ∀ z, a z → ∃ j, j < k ∧ points j = z) :
    n ≤ k * (2*s) :=
  phase_size p _ (preserve p x undo) n s hn hs
    (fun i hi => branches_differ_iff.mpr ⟨↑i,rfl,start i hi⟩)
    _ (incompatible _) a works k points cover

theorem time_bound (p : Nat → Layer) (x : Nat → Pair) (undo : Undoable p x)
    (t s k : Nat) (ht : 0 < t) (hs : 0 < s) (hk : 0 < k)
    (start : ∀ i : Nat, i < k*(2*t) → x 0 false i ≠ x 0 true i)
    (a : Region) (works : Phase (x s) a) (points : Nat → Int)
    (cover : ∀ z, a z → ∃ j, j < k ∧ points j = z) : t ≤ s := by
  have h := price p x undo _ s k (Nat.mul_pos hk (by omega)) hs start a works points cover
  have := Nat.le_of_mul_le_mul_left h hk
  omega

open Fold
abbrev Cell (m t : Nat) := Fin m × Site t

def exitWord (m t : Nat) (b : Bool) (i : Cell m t) : Bool :=
  parallelRun m t t (fun _ _ => b) i.1 i.2

variable {m t : Nat}

def center (ht : 0 < t) (j : Fin m) : Cell m t := (j, ⟨t, by omega⟩)

/-- Any single survivor can answer the branch question. -/
theorem any_center (ht : 0 < t) (a : Cell m t → Prop) :
    branch a (exitWord m t false) ≠ branch a (exitWord m t true) ↔
    ∃ j : Fin m, a (center ht j) := by
  rw [branches_differ_iff]
  constructor
  · rintro ⟨⟨j,i⟩,ha,h⟩
    have e : i = (⟨t, by omega⟩ : Site t) :=
      Fin.ext ((differing_sites m t ht j i).mp h)
    subst i
    exact ⟨j,ha⟩
  · rintro ⟨j,h⟩
    exact ⟨center ht j,h,(differing_sites m t ht j _).mpr rfl⟩

/-- Every survivor is needed to read the relative sign. -/
theorem every_center (ht : 0 < t) (hm : 0 < m) (a : Cell m t → Prop) :
    doubled a (exitWord m t false) (exitWord m t true) .plus ≠
    doubled a (exitWord m t false) (exitWord m t true) .minus ↔
    ∀ j : Fin m, a (center ht j) := by
  have orth : exitWord m t false ≠ exitWord m t true := by
    intro h
    let j : Fin m := ⟨0,hm⟩
    exact (differing_sites m t ht j (center ht j).2).mpr rfl (congrFun h (center ht j))
  rw [signs_differ_iff orth]
  constructor
  · intro off j
    apply Classical.byContradiction
    intro nope
    exact (differing_sites m t ht j (center ht j).2).mpr rfl (off (center ht j) nope)
  · intro all i out
    apply Classical.byContradiction
    intro h
    rcases i with ⟨j,i⟩
    have e : i = (⟨t, by omega⟩ : Site t) :=
      Fin.ext ((differing_sites m t ht j i).mp h)
    subst i
    exact out (all j)

end Collision
