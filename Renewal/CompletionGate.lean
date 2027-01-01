module

public import LocalWitness
public import EffectPower

@[expose] public section

/-!
# An occupied reversible payload controlled by global completion

The detector sees two nearby claimants. The additional coupling is a
conjugated transfer, so it works even when a path retraces its steps.
A gate in force certifies displacement from the launch at every date.
-/
namespace Completion
open Receiver Vacancy EffectPower

def on (n k : Int) := decide (label n k 1 = 1 ∧ label n k (n-1) = 1)
variable {n k l : Int}

theorem armed (hn : 4 ≤ n) (h : 4 ∣ n) {j : Int} (a : band n j k) :
    on n k = decide (j%2=1) := by
  unfold on
  rw [readout hn h a (by decide) (by omega),readout hn h a (by omega) (by omega)]
  simp

theorem valid (hn : 4 ≤ n) (h : 4 ∣ n)
    (launch : band n 0 k) (gate : on n l = true) :
    ∀ i, 0 < i → i < n → state n k i ≠ state n l i := by
  have z := of_decide_eq_true gate
  apply sound (by omega) h
  unfold completed agreeAt
  rw [readout hn h launch (by decide) (by omega),readout hn h launch (by omega) (by omega)]
  omega

theorem support (hn : 4 ≤ n) (h : on n k ≠ on n (k+1)) :
    mover n k = 1 ∨ mover n k = n-1 := by
  have t := (transfer n k (by omega)).2.2.2.2
  apply Classical.byContradiction
  intro no
  apply h
  unfold on label
  rw [t 1 (by decide) (by omega),t (n-1) (by omega) (by omega)]

variable {S : Type}
def programmed (p : S → S) (n k : Int) := if on n k then p else id
def move (p q : S → S) (n k l : Int) :=
  programmed q n k ⋄ programmed p n l

theorem rev {p q : S → S} (i : Inverse p q) (n k : Int) :
    Inverse (programmed p n k) (programmed q n k) := by
  unfold programmed
  split
  · exact i
  · exact ⟨rfl,rfl⟩

theorem idle {p q : S → S} (i : Inverse p q) (e : on n k = on n l) :
    move p q n k l = id := by
  unfold move
  have a : programmed p n l = programmed p n k := by simp [programmed,e]
  rw [a,(rev i n k).backward]

def path (p q : S → S) (n k : Int) : List Int → S → S
  | [] => id
  | l::ls => move p q n k l ⋄ path p q n l ls

theorem telescopes {p q : S → S} (i : Inverse p q) (n k l : Int) (ls : List Int) :
    path p q n k (ls ++ [l]) = move p q n k l := by
  induction ls generalizing k with
  | nil => rfl
  | cons j ls ih =>
    rw [List.cons_append,path,ih]
    unfold move
    rw [assoc,← assoc (programmed p n j), (rev i n j).forward,left]

theorem result {p q : S → S} (i : Inverse p q) (hn : 4 ≤ n) (h : 4 ∣ n)
    (a : band n 0 k) (ls : List Int) (l : Int) :
    path p q n k (ls ++ [l]) = programmed p n l := by
  rw [telescopes i, move]
  have e : programmed q n k = id := by unfold programmed; rw [armed hn h a];rfl
  rw [e,left]

end Completion
