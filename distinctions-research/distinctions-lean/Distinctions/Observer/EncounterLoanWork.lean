module

public import Distinctions.Observer.EncounterLoanPauli
public import Distinctions.Observer.EncounterLoanSlots

@[expose] public section

/-!
# Two stages on unknown work

At the first stage p indexes the pair of active letters and r
the pair of occupied lenders. At the second stage their roles
reverse. Amplitudes may be correlated across all four letters.
A further index is left untouched throughout the construction.
-/

noncomputable section
namespace Distinctions.Observer.EncounterLoan
open Matrix

def usePair (a b q : Bool) (w : Amplitudes) : Amplitudes :=
  decode (fun i => (sequence a b q : Mat) *ᵥ encode w i)

theorem signed (a b q : Bool) (w : Amplitudes) (p : Pair) :
    usePair a b q w p = if q && !(a || b) then -w p else w p := by
  unfold usePair
  rw [endpoint]
  split
  · have e : (fun i => ((↑(-1 : Matˣ) : Mat) *ᵥ encode w i)) = encode (-w) := by
      funext i j
      change ((-1 : Mat) *ᵥ encode w i) j = _
      rw [neg_mulVec,one_mulVec]
      simp [encode,mix]
      split_ifs <;> ring
    rw [e,restore]
    rfl
  · have e : (fun i => ((↑(1 : Matˣ) : Mat) *ᵥ encode w i)) = encode w := by
      funext i
      exact one_mulVec _
    rw [e,restore]

abbrev Jobs := Pair → Amplitudes

/-- Split the active pair into its symmetric and antisymmetric parts. -/
def stage (a b : Bool) (w : Jobs) : Jobs :=
  fun p r =>
    (usePair a b false (w p + w p.swap) r + usePair a b true (w p - w p.swap) r)/2

def order (a b : Bool) (p : Pair) := if a || b then p else p.swap

theorem active (a b : Bool) (w : Jobs) (p r : Pair) :
    stage a b w p r = w (order a b p) r := by
  unfold stage order
  rw [signed,signed]
  cases e : a || b <;> simp
  ring

def both (a b : Bool) (w : Jobs) : Jobs :=
  fun p r => stage a b (fun v u => stage a b w u v) r p

def route (a b : Bool) (p : Pair) := if a || b then p.swap else p

/-- Mechanical reflection swaps each pair after the two stages.
The equality holds for every coefficient of any external system. -/
theorem referenced {L : Type*} (a b : Bool) (ψ : L → Jobs) (l : L) (p r : Pair) :
    both a b (ψ l) p.swap r.swap = ψ l (route a b p) (route a b r) := by
  unfold both
  rw [active,active]
  unfold order route
  cases e : a || b <;> simp

end Distinctions.Observer.EncounterLoan
