module

public import Std

@[expose] public section

/-!
Discrete part of Handoff.md. A record consists of a direction and
a nonnegative level. The two additive charges are energy in units of
the level spacing and signed level. The pair indices are material
holders in spatial order. A successful exit separates those holders.
There is no assumption assigning the old levels to particular outputs.
Neither quantum channels nor any statement about the length of a dock
is formalized here.
-/

namespace Distinctions.Observer.ReturnCharges

structure Record where
  plus : Bool
  level : Nat
deriving Repr, DecidableEq

def velocity (a : Record) : Int := if a.plus then 1 else -1
def energy (a : Record) : Int := a.level
def signedLevel (a : Record) : Int := if a.plus then energy a else -energy a
def turn (a : Record) : Record := ⟨!a.plus, a.level⟩

def entering (a b : Record) : Prop := velocity b < velocity a
def separating (a b : Record) : Prop := velocity a < velocity b
def conserved (a b c d : Record) : Prop :=
  energy a + energy b = energy c + energy d ∧
  signedLevel a + signedLevel b = signedLevel c + signedLevel d

theorem turn_twice (a : Record) : turn (turn a) = a := by
  cases a
  simp [turn]

theorem reverse_energy (a : Record) : energy (turn a) = energy a := by
  rfl

theorem reverse_signed (a : Record) : signedLevel (turn a) = -signedLevel a := by
  rcases a with ⟨s, n⟩
  cases s <;> simp [turn, signedLevel, energy]

theorem reverse_velocity (a : Record) : velocity (turn a) = -velocity a := by
  rcases a with ⟨s, n⟩
  cases s <;> simp [turn, velocity]

theorem charges_reverse {a b c d : Record} (h : conserved a b c d) :
    conserved (turn c) (turn d) (turn a) (turn b) := by
  unfold conserved at *
  simp only [reverse_signed, reverse_energy]
  omega

theorem separating_iff (a b : Record) :
    separating a b ↔ a.plus = false ∧ b.plus = true := by
  unfold separating velocity
  cases a.plus <;> cases b.plus <;> decide

theorem unique_two {j k p q : Nat}
    (e : (j : Int) + k = (p : Int) + q)
    (s : (j : Int) - k = -(p : Int) + q) : p = k ∧ q = j := by
  omega

theorem unique_exit {a b c d : Record} (hi : entering a b)
    (ho : separating c d) (h : conserved a b c d) : c = b ∧ d = a := by
  obtain ⟨hb, ha⟩ := (separating_iff b a).mp hi
  obtain ⟨hc, hd⟩ := (separating_iff c d).mp ho
  rcases a with ⟨sa, j⟩
  rcases b with ⟨sb, k⟩
  rcases c with ⟨sc, p⟩
  rcases d with ⟨sd, q⟩
  change sa = true at ha
  change sb = false at hb
  change sc = false at hc
  change sd = true at hd
  subst sa; subst sb; subst sc; subst sd
  simp [conserved, signedLevel, energy] at h
  simp
  omega

theorem swap_allowed (a b : Record) : conserved a b b a := by
  unfold conserved
  omega

theorem exit_iff {a b c d : Record} (hi : entering a b) :
    (separating c d ∧ conserved a b c d) ↔ (c = b ∧ d = a) := by
  constructor
  · rintro ⟨ho,h⟩
    exact unique_exit hi ho h
  · rintro ⟨rfl,rfl⟩
    exact ⟨hi, swap_allowed _ _⟩

theorem exit_reversed {a b c d : Record} (hi : entering a b)
    (ho : separating c d) (h : conserved a b c d) :
    entering (turn c) (turn d) ∧ separating (turn a) (turn b) ∧
    conserved (turn c) (turn d) (turn a) (turn b) := by
  refine ⟨?_,?_,charges_reverse h⟩
  · unfold entering
    unfold separating at ho
    rw [reverse_velocity, reverse_velocity]
    omega
  · unfold separating
    unfold entering at hi
    rw [reverse_velocity, reverse_velocity]
    omega

theorem energy_only_bypass (a b : Record) (hi : entering a b) :
    separating (turn a) (turn b) ∧
    energy a + energy b = energy (turn a) + energy (turn b) ∧
    (turn a).level = a.level ∧ (turn b).level = b.level := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold separating
  unfold entering at hi
  rw [reverse_velocity, reverse_velocity]
  omega

theorem transparent_bypass (a b : Record) : conserved a b a b := by
  exact ⟨rfl, rfl⟩

-- Three incoming levels 1,3,2 become 2,2,2 in one joint charge sector.
-- Even the multiset of levels can change if the scatterer has three inputs.
theorem three_ambiguity :
    let a : Record := ⟨true,1⟩
    let b : Record := ⟨true,3⟩
    let c : Record := ⟨false,2⟩
    let s : Record := ⟨true,2⟩
    energy a + energy b + energy c = energy c + energy s + energy s ∧
    signedLevel a + signedLevel b + signedLevel c =
      signedLevel c + signedLevel s + signedLevel s ∧
    a.level ≠ s.level ∧ a.level ≠ c.level := by
  decide

end Distinctions.Observer.ReturnCharges
