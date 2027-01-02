module

public import Std

@[expose] public section

/- C17. Proofs of the receiver lookup, exceptional job rule, marker algebra and
   latency accounting. The header table and finite trajectories are in check.py. -/
namespace C17.Ports

variable {V : Type}

/-- y is the receiver of an a-job, S its b successor, P the inverse port.
    Only the b-first job at S o lacks a marker among the b departures. -/
theorem receiverLookup (S P : V → V) (left : ∀ t, P (S t) = t)
    (right : ∀ t, S (P t) = t) (o x : V) :
    (P x = o ↔ x = S o) ∧ (∀ y, S y = x → y = P x) := by
  constructor
  · constructor
    · intro h
      rw [← h, right]
    · intro h
      rw [h, left]
  · intro y h
    rw [← h, left]

/-- Local detection using the unique start of the rewritten run. -/
theorem skipTest (S P R : V → V) (left : ∀ t, P (S t) = t)
    (right : ∀ t, S (P t) = t) (o x : V) (written : V → Prop)
    (run : ∀ t, (written t ∧ ¬ written (R t)) ↔ t = o) :
    (written (P x) ∧ ¬ written (R (P x))) ↔ x = S o := by
  exact (run (P x)).trans (receiverLookup S P left right o x).1

/-- The ordinary double predecessor gives the actual departure. -/
theorem recoverSource (A B P Q : V → V) (ha : ∀ t, P (A t) = t)
    (hb : ∀ t, Q (B t) = t) (x : V) :
    P (Q (B (A x))) = x := by rw [hb, ha]

theorem markerReuse (old new : Bool) :
    (new ^^ ((old ^^ old) ^^ new)) = false ∧
    (new ^^ (old ^^ new)) = old := by
  cases old <;> cases new <;> decide

theorem lifetime (n j k : Nat) (hj : j < n) (hk : k < n) :
    n + 1 ≤ 2*n+k-j ∧ 2*n+k-j ≤ 3*n-1 := by omega

end C17.Ports
