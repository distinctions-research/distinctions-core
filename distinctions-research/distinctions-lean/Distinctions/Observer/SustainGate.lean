module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Function.Basic

@[expose] public section

/-!
One exchange. Each site carries a private axis and a stored correction.
A newcomer presents one sign and has a separate local axis. Three pilots
arrive independently. The address wired on the load uses only their signs.
-/

namespace Distinctions.Observer.Recruit

abbrev Reader := Bool × Bool
abbrev Pilot := Bool × Bool × Bool
abbrev Port := Bool × Bool

def sense (x : Reader) : Bool := x.1 ^^ x.2
def install (r : Reader) : Reader := (r.2, r.1 ^^ r.2)
def release (x : Reader) : Reader := (sense x, x.1)

theorem calibration : ∀ r, sense (install r) = r.1 := by decide
theorem undo : ∀ x, install (release x) = x := by decide
theorem export_record : ∀ r, release (install r) = r := by decide

def port (h : Pilot) : Port := (h.1 ^^ h.2.2, h.2.1 ^^ h.2.2)
def readings (y z a : Bool) (h : Pilot) : Pilot := (h.1 ^^ y, h.2.1 ^^ z, h.2.2 ^^ a)
def hit (y z a : Bool) (h : Pilot) : Bool := port (readings y z a h) == port h

theorem coincidence : ∀ y z a h, hit y z a h = true ↔ y = a ∧ z = a := by decide

theorem missing_read : ∀ h : Pilot,
    port (!h.1, h.2) ≠ port h ∧ port (h.1, !h.2.1, h.2.2) ≠ port h ∧
    port (h.1, h.2.1, !h.2.2) ≠ port h := by decide

/-- Even knowing both teacher signs, flipping probe and last pilot
gives identical readings and a different key. -/
theorem hidden_probe : ∀ y z a (h : Pilot),
    readings y z (!a) (h.1, h.2.1, !h.2.2) = readings y z a h ∧
    port (h.1, h.2.1, !h.2.2) ≠ port h := by decide

theorem no_tag : ∀ a : Bool, sense (a, false) ≠ sense (!a, false) := by decide

abbrev Cell := Reader × Reader × Bool
def swapIn (c : Cell) : Cell := (install c.2.1, release c.1, !c.2.2)
def probe (c : Cell) : Bool := if c.2.2 then c.2.1.1 else sense c.1
def step (y z : Reader) (h : Pilot) (c : Cell) : Cell :=
  if hit (sense y) (sense z) (probe c) h then swapIn c else c

theorem reverse_probe : ∀ c, probe (swapIn c) = probe c := by decide
theorem swap_twice : ∀ c, swapIn (swapIn c) = c := by decide

theorem reversible (y z : Reader) (h : Pilot) : Function.Involutive (step y z h) := by
  intro c
  unfold step
  split <;> simp_all [reverse_probe, swap_twice]

theorem trained_on_sale (y z : Reader) (h : Pilot) (x r : Reader) :
    let c := step y z h (x, r, true)
    c.2.2 = false → sense c.1 = sense y ∧ sense c.1 = sense z ∧ c.2.1 = release x := by
  simp only [step, probe, if_true, coincidence, swapIn, calibration]
  split <;> simp_all [calibration]

/-- The switch acts on two continuing jobs of any type. -/
def carry {α : Type} (y z : Reader) (h : Pilot) (s : Cell × α × α) : Cell × α × α :=
  if hit (sense y) (sense z) (probe s.1) h then (swapIn s.1, s.2.2, s.2.1) else s

theorem carry_twice {α : Type} (y z : Reader) (h : Pilot) :
    Function.Involutive (carry (α := α) y z h) := by
  rintro ⟨c, a, b⟩
  by_cases H : hit (sense y) (sense z) (probe c) h = true <;>
    simp [carry, H, reverse_probe, swap_twice]

end Distinctions.Observer.Recruit
