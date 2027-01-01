module

public import Distinctions.Observer.WitnessMergeSeven

@[expose] public section

/-!
# Protected launches

Block the sites so that one chosen site in each block can be recovered
from the next block by a fixed inverse. The update of every public word
uses the new label. The label rule may act across blocks.
-/

namespace Distinctions.Observer.WitnessMerge.Shield

open Seven

abbrev Cell := Color × Letter
abbrev Input (b : Nat) := Fin b → Color
abbrev Block (b : Nat) := Fin b → Cell

variable {I : Type} {b : Nat}

def quiet (z : Cell) : Prop := z.1 = 0 ∧ delta z.2 = 0

def clear (z : Block b) : Prop := ∀ j, quiet (z j)

def initial (x : I → Input b) : I → Block b := fun i j => (x i j,0)

structure Law (I : Type) (b : Nat) where
  step : (I → Block b) → (I → Block b)
  inj : ∀ ⦃x y⦄, step x = step y → x = y
  update : ∀ (y : I → Block b) i j,
    (step y i j).1 = push (y i j).1 (step y i j).2
  center : Fin b
  back : I → Block b → Cell
  recover : ∀ (y : I → Block b) i, back i (step y i) = y i center

variable (L : Law I b)

def run (n : Nat) (x : I → Input b) := iterate L.step (initial x) n

def Protected : Prop :=
  ∀ (n : Nat) (x : I → Input b) i j, x i j = 0 → (run L n x i j).1 = 0

/-- One public failure anywhere in this block over three consecutive dates. -/
def exposed (n : Nat) (x : I → Input b) (i : I) : Prop :=
  ∃ j, (run L n x i j).1 ≠ 0 ∨ (run L (n+1) x i j).1 ≠ 0 ∨
    (run L (n+2) x i j).1 ≠ 0

theorem distinct (n : Nat) : ∀ ⦃x y⦄, run L n x = run L n y → x = y := by
  induction n with
  | zero =>
    intro x y h
    funext i j
    exact congrArg (fun f => (f i j).1) h
  | succ n ih => exact fun _ _ h => ih (L.inj h)

theorem idle (n : Nat) (x : I → Input b) (i : I) (j : Fin b)
    (old : (run L n x i j).1 = 0) (new : (run L (n+1) x i j).1 = 0) :
    quiet (run L (n+1) x i j) := by
  refine ⟨new,?_⟩
  have h : (run L (n+1) x i j).1 = push (run L n x i j).1 (run L (n+1) x i j).2 :=
    L.update (run L n x) i j
  rw [new, old] at h
  have eq : ∀ z : Letter, 0 = push 0 z → delta z = 0 := by decide
  exact eq _ h

theorem silent (n : Nat) (x : I → Input b) (i : I) (free : ¬ exposed L n x i) :
    clear (run L (n+1) x i) ∧ clear (run L (n+2) x i) := by
  have eq (j : Fin b) :
      (run L n x i j).1 = 0 ∧ (run L (n+1) x i j).1 = 0 ∧ (run L (n+2) x i j).1 = 0 := by
    exact ⟨Classical.byContradiction fun h => free ⟨j,Or.inl h⟩,
      Classical.byContradiction fun h => free ⟨j,Or.inr (Or.inl h)⟩,
      Classical.byContradiction fun h => free ⟨j,Or.inr (Or.inr h)⟩⟩
  exact ⟨fun j => idle L n x i j (eq j).1 (eq j).2.1,
    fun j => idle L (n+1) x i j (eq j).2.1 (eq j).2.2⟩

def isolated : Input b := fun j => if j = L.center then 1 else 0

/-- Charge a handoff only on a particular isolated launch. Every other
site in that block started in agreement. -/
def spilled (n : Nat) (x : I → Input b) (i : I) : Prop :=
  x i = isolated L ∧ ∃ t, t ≤ n ∧ ∃ j, j ≠ L.center ∧ (run L t x i j).1 ≠ 0

theorem protected_never (shield : Protected L) (n : Nat) (x : I → Input b) (i : I) :
    ¬ spilled L n x i := by
  rintro ⟨e,t,_,j,h,fail⟩
  exact fail (shield t x i j (by simp [e,isolated,h]))

theorem persists (i : I)
    (ok : ∀ z, clear z → quiet (L.back i z))
    (x : I → Input b) (launch : x i = isolated L) (n : Nat) (free : ¬ spilled L n x i) :
    ¬quiet (run L n x i L.center) := by
  induction n with
  | zero =>
    intro h
    have e : x i L.center = 0 := h.1
    rw [launch] at e
    simp [isolated] at e
  | succ n ih =>
    intro h
    have all : clear (run L (n+1) x i) := by
      intro j
      by_cases e : j = L.center
      · exact e.symm ▸ h
      have z (t : Nat) (ht : t ≤ n+1) : (run L t x i j).1 = 0 :=
        Classical.byContradiction fun bad => free ⟨launch,t,ht,j,e,bad⟩
      exact idle L n x i j (z n (by omega)) (z _ (by omega))
    have p := ok _ all
    have e : L.back i (run L (n+1) x i) = run L n x i L.center :=
      L.recover (run L n x) i
    rw [e] at p
    apply ih _ p
    rintro ⟨g,t,ht,r⟩
    exact free ⟨g,t,by omega,r⟩

/-- A forced public failure at one of three dates, or an earlier spill. The choice
of launch word or output word may depend on the block. -/
theorem alternative (i : I) :
    (∀ n x, x i = isolated L → exposed L n x i ∨ spilled L (n+1) x i) ∨
    ∃ z, clear z ∧ ∀ n x, run L (n+2) x i = z → exposed L n x i := by
  by_cases ok : ∀ z, clear z → quiet (L.back i z)
  · left
    intro n x h
    by_cases paid : exposed L n x i
    · exact Or.inl paid
    exact Or.inr (Classical.byContradiction fun free =>
      persists L i ok x h _ free ((silent L n x i paid).1 L.center))
  right
  apply Classical.byContradiction
  intro missing
  apply ok
  intro z clearZ
  apply Classical.byContradiction
  intro back
  apply missing
  refine ⟨z,clearZ,?_⟩
  intro n x e
  apply Classical.byContradiction
  intro free
  have r : L.back i (run L (n+2) x i) = run L (n+1) x i L.center :=
    L.recover (run L (n+1) x) i
  rw [e] at r
  exact back (r.symm ▸ (silent L n x i free).1 L.center)

end Distinctions.Observer.WitnessMerge.Shield
