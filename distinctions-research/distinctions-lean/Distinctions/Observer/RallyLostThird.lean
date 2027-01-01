module

public import Distinctions.Observer.RallyLostGas

@[expose] public section

/-!
# The third return changes the ranking

Each fixed mark on the first job represents one of four equally likely
openings. Each round has sixteen possible ordered flank differences.
Conditioning on both channels being restored forces the final two
differences, so we can count three rounds by branching on just two.
-/

namespace Distinctions.Observer.Lost.Gas

local infixl:65 " ⊞ " => add

/-- The admissible flank differences are among 0,1,2. -/
theorem options (x : State) (f : Flanks) (ok : meet x f) :
    f.1.val < 3 ∧ f.2.val < 3 := by
  have r : ∀ a d : Mark, turn a d → d.val < 3 := by decide
  have e := Bool.and_eq_true _ _ |>.mp ok
  exact ⟨r _ _ e.1,r _ _ e.2⟩

def finish (x : State) : Flanks := ((center x).p,(center x).q)

/-- Within a surviving prefix at most one ordered final choice restores
both channels. The final choice itself must still be checked for survival. -/
theorem exactly (x : State) (f : Flanks) :
    channels (step x f) = true ↔ f = finish x := by
  have z : ∀ a b : Mark, a ⊞ b = 0 ↔ b = a := by decide
  simp only [step,channels,side,finish,decide_eq_true_eq,z,Prod.ext_iff]

structure Scores where
  sameLow : Nat
  sameHigh : Nat
  changedLow : Nat
  changedHigh : Nat
  deriving DecidableEq, Repr

def none : Scores := ⟨0,0,0,0⟩

def pool (x y : Scores) : Scores :=
  ⟨x.sameLow+y.sameLow,x.sameHigh+y.sameHigh,x.changedLow+y.changedLow,x.changedHigh+y.changedHigh⟩

def score (origin : State) (x : State) : Scores :=
  if x.a = origin.a ∧ x.b = origin.b then
    if low x.a then ⟨1,0,0,0⟩ else ⟨0,1,0,0⟩
  else if low x.a then ⟨0,0,1,0⟩ else ⟨0,0,0,1⟩

def last (origin x : State) : Scores :=
  let f := finish x
  if meet x f then score origin (step x f) else none

def three (f : Mark → Scores) := pool (f 0) (pool (f 1) (f 2))

def branch (x : State) (remaining : State → Scores) : Scores :=
  three fun u => three fun v =>
    if meet x (u,v) then remaining (step x (u,v)) else none

def afterThree (g a : Mark) : Scores :=
  let x := start g a
  branch x fun y => branch y (last x)

def census (g : Mark) := pool (afterThree g 0) (afterThree g 2)

/-- One representative per high bit. Complementing both low bits gives
a bijection to the other two starts. -/
theorem sample_one : census 1 = ⟨12,12,8,0⟩ := by decide

theorem sample_alpha : census 2 = ⟨12,12,2,2⟩ := by decide

def choices (a : Mark) : Nat := if low a then 3 else 2

def weight (x : State) : Nat := choices (center x).a * choices (center x).b

def four (f : Mark → Nat) := f 0 + f 1 + f 2 + f 3

def legalCount (x : State) : Nat :=
  four fun u => four fun v => if meet x (u,v) then 1 else 0

theorem weighted (x : State) : legalCount x = weight x := by
  have f : ∀ a b : Mark, (four fun u => four fun v =>
      if turn a u && turn b v then 1 else 0) = choices a * choices b := by decide
  exact f (center x).a (center x).b

theorem next_count (x : State) :
    (gap x = 1 → legalCount x = if low x.a then 4 else 9) ∧
    (gap x = 2 → legalCount x = 6) := by
  rw [weighted]
  have f : ∀ a b : Mark,
      (a ⊞ b = 1 → choices (a ⊞ write (a ⊞ b)) * choices (b ⊞ write (a ⊞ b)) =
        if low a then 4 else 9) ∧
      (a ⊞ b = 2 → choices (a ⊞ write (a ⊞ b)) * choices (b ⊞ write (a ⊞ b)) = 6) :=
    by decide
  exact f _ _

def original (g : Mark) := legalCount (start g 0) + legalCount (start g 2)

def trials (x : Scores) : Nat :=
  16*(x.sameLow+x.sameHigh+x.changedLow+x.changedHigh)

def next (g : Mark) (x : Scores) : Nat :=
  (x.sameLow+x.changedLow)*weight (start g 0) + (x.sameHigh+x.changedHigh)*weight (start g 2)

def full (x : Scores) : Scores := ⟨x.sameLow,x.sameHigh,0,0⟩

/-- Denominators count the two opening high bits and all sixteen choices
of the next flanks. The middle test admits histories with changed marks. -/
theorem reversal :
    original 1 = 13 ∧ original 2 = 12 ∧
    trials (census 1) = 512 ∧ trials (census 2) = 448 ∧
    128 * next 1 (census 1) = 47 * trials (census 1) ∧
    128 * next 2 (census 2) = 48 * trials (census 2) ∧
    32 * next 1 (full (census 1)) = 13 * trials (full (census 1)) ∧
    32 * next 2 (full (census 2)) = 12 * trials (full (census 2)) := by
  rw [sample_one,sample_alpha]
  decide

end Distinctions.Observer.Lost.Gas
