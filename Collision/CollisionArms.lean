module

public import CollisionAmplify

@[expose] public section

/-!
# A reader triggered by the end of a record

One excitation, in a superposition of two approaches. The left arm
carries its final mark and the right arm has none at the center.
In track order (mark, east, west), mix 110 and 001 at site i just
when site i+1 is blank. The reverse uses the same mixer. No additional
traveling markers are needed. Right and left are physically distinct.

The flip below exchanges the two local words of one Hadamard block.
It preserves every trigger and every other site's local word. These
facts justify simultaneous commuting blocks on a finite register.
The amplitude calculation is for the stated two histories.
-/

namespace Collision.Arms
open Wave Amplify Readout

def blank (x : State) (i : Int) : Prop :=
  x (i,.mark) = false ∧ x (i,.east) = false ∧ x (i,.west) = false

def ready (x : State) (i : Int) : Prop :=
  x (i,.east) ≠ x (i,.west) ∧ x (i,.mark) = x (i,.east) ∧ blank x (i+1)

open Classical in
noncomputable def flip (x : State) (i : Int) : State :=
  fun c => if c.1 = i ∧ ready x i then !(x c) else x c

theorem other (x : State) (i j : Int) (ne : j ≠ i) (g : Track) :
    flip x i (j,g) = x (j,g) := by simp [flip,ne]

theorem blank_fixed (x : State) (i j : Int) : blank (flip x i) j ↔ blank x j := by
  by_cases h : j = i
  · subst j
    by_cases yes : ready x i
    · have diff := yes.1
      simp [blank,flip,yes]
      cases he : x (i,.east) <;> cases hw : x (i,.west) <;> simp_all
    · simp [blank, flip,yes]
  · simp [blank,other _ _ _ h]

theorem triggers_fixed (x : State) (i j : Int) :
    ready (flip x i) j ↔ ready x j := by
  unfold ready
  rw [blank_fixed]
  by_cases h : j = i
  · subst j
    by_cases yes : ready x i <;> simp [flip,yes]
  · simp [other _ _ _ h]

open Classical in
theorem flip_apply (x : State) (i : Int) (c : Cell) :
    flip x i c = (if c.1 = i ∧ ready x i then !(x c) else x c) := rfl

theorem involution (x : State) (i : Int) : flip (flip x i) i = x := by
  funext c
  rw [flip_apply, triggers_fixed, flip_apply]
  split <;> simp

theorem commute (x : State) (i j : Int) : flip (flip x i) j = flip (flip x j) i := by
  funext c
  rw [flip_apply, flip_apply (flip x j), triggers_fixed, triggers_fixed, flip_apply, flip_apply]
  split <;> split <;> rfl

/-- The moving excitation can change direction, never its count. -/
def count (x : State) (i : Int) : Nat :=
    (x (i,.east)).toNat + (x (i,.west)).toNat

theorem count_fixed (x : State) (i j : Int) : count (flip x i) j = count x j := by
  by_cases h : j = i
  · subst j
    by_cases yes : ready x i
    · have diff := yes.1
      simp [count,flip,yes]
      cases he : x (i,.east) <;> cases hw : x (i,.west) <;> simp_all
    · simp [count,flip,yes]
  · simp [count,other _ _ _ h]

def arm (d : Int) (b : Bool) : State
  | (i,.mark) =>
      if b then (if ((0 < i ∧ i ≤ d) ∨ (d < i ∧ i ≤ 0)) then true else false)
      else (if ((-d ≤ i ∧ i ≤ 0) ∨ (0 < i ∧ i < -d)) then true else false)
  | (i,.east) => decide (i = -d) && !b
  | (i,.west) => decide (i = d) && b

theorem moves_arm (d : Int) (b : Bool) : step (arm d b) = arm (d-1) b := by
  funext ⟨i,g⟩
  have parity (x y : Bool) : (x ^^ y) = true ↔ ¬(x = true ↔ y = true) := by
    cases x <;> cases y <;> simp
  cases g <;> cases b <;> rw [Bool.eq_iff_iff] <;> simp [step,arm,parity] <;> omega

theorem sole (d i : Int) (b : Bool) :
    count (arm d b) i = if i = (if b then d else -d) then 1 else 0 := by
  cases b <;> simp [count,arm,Bool.toNat]

theorem fires (d i : Int) (b : Bool) :
    ready (arm d b) i ↔ d = 0 ∧ i = 0 := by
  cases b <;> simp [ready,blank,arm,-Bool.decide_and,-Bool.decide_or] <;> omega

theorem changes (d i : Int) :
    (∃ g : Track, arm d false (i,g) ≠ arm d true (i,g)) ↔ live d i := by
  constructor
  · rintro ⟨g,h⟩
    cases g <;> simp [arm,-Bool.decide_and,-Bool.decide_or] at h <;> unfold live <;> omega
  · intro h
    unfold live at h
    by_cases w : i = d
    · exact ⟨.west, by simp [arm,w]⟩
    by_cases e : i = -d
    · exact ⟨.east, by simp [arm,e]⟩
    exact ⟨.mark, by simp [arm,-Bool.decide_and,-Bool.decide_or]; omega⟩

theorem meeting_block (b : Bool) : flip (arm 0 b) 0 = arm 0 (!b) := by
  funext ⟨i,g⟩
  by_cases h : i = 0
  · subst i
    cases b <;> cases g <;> simp [flip,fires,arm]
  · rw [other _ _ _ h]
    cases b <;> cases g <;> simp [arm,h,-Bool.decide_and,-Bool.decide_or] <;> omega

theorem sign_visible (d : Int) (a : Int → Prop) :
    phase (arm d false) (arm d true) a ↔ ∀ i, live d i → a i := by
  have ne : arm d false ≠ arm d true := by
    intro eq
    obtain ⟨g,h⟩ := (changes d 0).mpr (by unfold live; omega)
    exact h (congrFun eq (0,g))
  unfold phase
  rw [signs_differ_iff ne]
  constructor
  · intro off i present
    obtain ⟨g,h⟩ := (changes d i).mpr present
    exact Classical.byContradiction fun out => h (off (i,g) out)
  · intro all c out
    exact Classical.byContradiction fun h => out (all c.1 ((changes d c.1).mp ⟨c.2,h⟩))

/-- Only the first arm is inspected here. The predicates below guarantee
that the other arm has the same triggers, and that the active block
has the first arm in its 110 slot. -/
def enabled (w : Bool → State) : Prop := ∃ i, ready (w false) i

theorem trigger (d : Int) : enabled (arm d) ↔ d = 0 := by
  simp [enabled,fires]

theorem orientation :
    arm 0 false (0,.east) = true ∧ arm 0 true (0,.west) = true := by decide

structure Beam where
  words : Bool → State
  coeff : Pair
  scale : Nat

open Classical in
noncomputable def advance (a : Beam) : Beam :=
  let w := fun b => step (a.words b)
  if enabled w then ⟨w, mix a.coeff, a.scale+1⟩ else ⟨w,a.coeff,a.scale⟩

def start (d : Nat) (s : Bool) : Beam := ⟨arm d,input s,1⟩

noncomputable def after : Nat → Beam → Beam
  | 0, x => x
  | t+1, x => advance (after t x)

def solution (d t : Nat) (s : Bool) : Beam :=
  ⟨arm (↑d-↑t), if d ≤ t then result s else input s, if d ≤ t then 2 else 1⟩

theorem exact_run (d : Nat) (hd : 0 < d) (s : Bool) (t : Nat) :
    after t (start d s) = solution d t s := by
  induction t with
  | zero => simp [after,solution,start,Nat.not_le.mpr hd]
  | succ t ih =>
    have w : (d : Int) - t - 1 = (d : Int) - ↑(t+1) := by omega
    rw [after,ih]
    simp only [solution,advance,moves_arm,w,trigger]
    by_cases h : d = t+1
    · subst d
      simp [decode, show ¬ t+1 ≤ t by omega]
    · have ne : (d : Int) - ↑(t+1) ≠ 0 := by omega
      have same : d ≤ t+1 ↔ d ≤ t := by omega
      simp only [ite_eq_right ne,same]

theorem no_early_reader (d : Nat) (hd : 0 < d) (s : Bool) (t : Nat) (early : t < d) :
    let a := after t (start d s)
    a.coeff = input s ∧ a.scale = 1 ∧
    ¬ phase (a.words false) (a.words true) (fun i => i = 0) := by
  rw [exact_run d hd]
  simp only [solution,ite_eq_right (Nat.not_le.mpr early),sign_visible]
  refine ⟨trivial,trivial,?_⟩
  intro h
  have := h (↑d-↑t) (by unfold live; omega)
  omega

theorem surviving (d : Nat) (hd : 0 < d) (s : Bool) (t : Nat) (late : d ≤ t) :
    let a := after t (start d s)
    a.coeff = result s ∧ a.scale = 2 ∧ a.words s = arm (↑d-↑t) s := by
  rw [exact_run d hd]
  simp [solution,late]

theorem broadcasts (d : Nat) (hd : 0 < d) (t : Nat) (late : d ≤ t) (i : Int) :
    (∃ g : Track, (after t (start d false)).words false (i,g) ≠
      (after t (start d true)).words true (i,g)) ↔
      (↑d : Int) - ↑t ≤ i ∧ i ≤ (↑t : Int) - ↑d := by
  rw [(surviving d hd false t late).2.2,(surviving d hd true t late).2.2,changes]
  unfold live
  omega

end Collision.Arms
