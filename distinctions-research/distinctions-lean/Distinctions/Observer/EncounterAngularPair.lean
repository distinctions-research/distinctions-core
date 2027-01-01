module

public import Distinctions.Observer.EncounterAngularCycle

@[expose] public section

/-!
# Delivery at a pair of independently prepared routes

Signed half-exchanges act on the antisymmetric work sector. On
the symmetric sector both angular conversions act without the
pulses. A common reversal of the two signs leaves the delivery
unchanged. Tensor coordinates are tested on arbitrary pairs of
vectors, including all products of basis vectors.
-/

noncomputable section
namespace Distinctions.Observer.EncounterAngular

def phase (b : Bool) := if b then Complex.I else -Complex.I

def target (a b : Bool) : ℂ := if a = b then -1 else 1

theorem two_signs (a b d : Bool) : phase (a ^^ d) * phase (b ^^ d) = target a b := by
  cases a <;> cases b <;> cases d <;> simp [phase,target,Complex.I_mul_I]

abbrev Ix := Option Axis

def entry (s : Arm) : Ix → Ix → ℂ
  | none,none => s.1
  | some i,none => s.2.1 i
  | none,some a => s.2.2.1 a
  | some i,some a => s.2.2.2 i a

theorem entry_scale (z : ℂ) (s : Arm) (i a : Ix) : entry (z • s) i a = z * entry s i a := by
  cases i <;> cases a <;> rfl

theorem entry_sum (s t : Arm) (i a : Ix) :
    entry (s+t) i a = entry s i a + entry t i a := by
  cases i <;> cases a <;> rfl

def signed (b : Bool) (s : Arm) := visit (phase b) (move (visit (phase b) s))

theorem delivery {s t : Arm} (hs : s ∈ support) (ht : t ∈ support)
    (a b d : Bool) (i j k l : Ix) :
    entry (signed (a ^^ d) s) i j * entry (signed (b ^^ d) t) k l =
      target a b * (entry (move s) i j * entry (move t) k l) := by
  rw [signed,signed,two_visits _ hs,two_visits _ ht,entry_scale,entry_scale,← two_signs a b d]
  ring

/-- Every coherent sum, with coefficients that may be indexed
separately for each value of an arbitrary reference. -/
theorem superposition {I : Type} [Fintype I] (z : I → ℂ) (s t : I → Arm)
    (hs : ∀ n, s n ∈ support) (ht : ∀ n, t n ∈ support) (a b d : Bool) (i j k l : Ix) :
    (∑ n, z n * (entry (signed (a ^^ d) (s n)) i j * entry (signed (b ^^ d) (t n)) k l)) =
      target a b * ∑ n, z n * (entry (move (s n)) i j * entry (move (t n)) k l) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [delivery (hs n) (ht n)]
  ring

/-- The two encounters need not have the same partners or signs. -/
theorem reusable {s : Arm} (hs : s ∈ support) (b c : Bool) :
    signed b s = phase b • move s ∧ signed c (move s) = phase c • s := by
  exact ⟨two_visits _ hs,(two_visits _ (remains hs)).trans (by rw [exchange_twice])⟩

end Distinctions.Observer.EncounterAngular
