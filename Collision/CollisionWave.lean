module

public import CollisionReadout

@[expose] public section

/-!
# A reversible collision with one moment of local phase access

A site has one stationary bit and two bits in transit. Each incoming
1 toggles the stationary bit before moving on. Every site runs the
same rule at every time. The prepared pair of branches is special.

The infinite line organizes the update. For the quantum interpretation
use a finite interval containing the full causal region of the experiment,
or a ring large enough for no wrapping. The density kernels are finite
basis-entry formulas. No infinite tensor-product claim is needed.
-/
namespace Collision.Wave
open Readout

inductive Track where | mark | east | west
abbrev Cell := Int × Track
abbrev State := Cell → Bool

def step (x : State) : State
  | (i, .mark) => x (i,.mark) ^^ x (i,.east) ^^ x (i,.west)
  | (i, .east) => x (i-1,.east)
  | (i, .west) => x (i+1,.west)

def back (x : State) : State
  | (i, .mark) => x (i,.mark) ^^ x (i+1,.east) ^^ x (i-1,.west)
  | (i, .east) => x (i+1,.east)
  | (i, .west) => x (i-1,.west)

theorem reversible (x : State) : back (step x) = x ∧ step (back x) = x := by
  constructor <;> funext ⟨i,a⟩ <;> cases a <;> simp [step, back]
  · cases x (i,.mark) <;> cases x (i,.east) <;> cases x (i,.west) <;> rfl
  · cases x (i,.mark) <;> cases x (i+1,.east) <;> cases x (i-1,.west) <;> rfl

/-- Signed distance to the meeting. At positive d the pulses approach.
At negative d they recede one site ahead of the marked interval. -/
def profile (d : Int) (b : Bool) : State
  | (i,.mark) => if (-d ≤ i ∧ i ≤ d) ∨ (d < i ∧ i < -d) then b else false
  | (i,.east) => if i = -d then b else false
  | (i,.west) => if i = d then b else false

theorem moves (d : Int) (b : Bool) : step (profile d b) = profile (d-1) b := by
  funext ⟨i,a⟩
  cases a <;> simp only [step, profile] <;>
    split <;> split <;> try split <;> try split
  all_goals first | omega | cases b <;> rfl

def run : Nat → State → State
  | 0, x => x
  | t+1, x => step (run t x)

theorem trajectory (d : Int) (b : Bool) (t : Nat) :
    run t (profile d b) = profile (d - t) b := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run, ih, moves]
    have : d - ↑t - 1 = d - ↑(t+1) := by omega
    rw [this]

def observe (a : Int → Prop) : Cell → Prop := fun c => a c.1
def live (d i : Int) : Prop := (-d ≤ i ∧ i ≤ d) ∨ (d ≤ i ∧ i ≤ -d)

/-- Count a site once even when it holds several copies. -/
theorem record (d i : Int) :
    (∃ a : Track, profile d false (i,a) ≠ profile d true (i,a)) ↔ live d i := by
  constructor
  · rintro ⟨a,h⟩
    cases a <;> simp [profile] at h <;> unfold live <;> omega
  · intro h
    unfold live at h
    by_cases e : i = -d
    · exact ⟨.east, by simp [profile,e]⟩
    by_cases w : i = d
    · exact ⟨.west, by simp [profile,w]⟩
    exact ⟨.mark, by simp [profile]; omega⟩

theorem distinct (d : Int) : profile d false ≠ profile d true := by
  intro eq
  obtain ⟨a,ne⟩ := (record d 0).mpr (by unfold live; omega)
  exact ne (congrFun eq (0,a))

theorem branch_access (d : Int) (a : Int → Prop) :
    branch (observe a) (profile d false) ≠ branch (observe a) (profile d true) ↔
    ∃ i, a i ∧ live d i := by
  rw [branches_differ_iff]
  constructor
  · rintro ⟨⟨i,g⟩,h,ne⟩
    exact ⟨i,h,(record d i).mp ⟨g,ne⟩⟩
  · rintro ⟨i,h,l⟩
    obtain ⟨g,ne⟩ := (record d i).mpr l
    exact ⟨(i,g),h,ne⟩

def phase (x y : State) (a : Int → Prop) : Prop :=
  doubled (observe a) x y .plus ≠ doubled (observe a) x y .minus

theorem phase_access (d : Int) (a : Int → Prop) :
    phase (profile d false) (profile d true) a ↔ ∀ i, live d i → a i := by
  unfold phase
  rw [signs_differ_iff (distinct d)]
  constructor
  · intro off i present
    obtain ⟨g,ne⟩ := (record d i).mpr present
    exact Classical.byContradiction fun h => ne (off (i,g) h)
  · intro all c out
    exact Classical.byContradiction fun h => out (all c.1 ((record d c.1).mp ⟨c.2,h⟩))

/-- The complete detection window for a stationary instrument of radius r. -/
theorem window (d t r : Nat) :
    phase (run t (profile d false)) (run t (profile d true))
      (fun i => -(r : Int) ≤ i ∧ i ≤ (r : Int)) ↔ t ≤ d+r ∧ d ≤ t+r := by
  rw [trajectory,trajectory,phase_access]
  constructor
  · intro h
    have := h (↑d - ↑t) (by unfold live; omega)
    omega
  · intro bound i h
    unfold live at h
    omega

theorem instant (d t : Nat) :
    phase (run t (profile d false)) (run t (profile d true))
      (fun i => i = 0) ↔ t = d := by
  rw [trajectory,trajectory,phase_access]
  constructor
  · intro h
    have := h (↑d - ↑t) (by unfold live; omega)
    omega
  · intro h i l
    unfold live at l
    omega

end Collision.Wave
