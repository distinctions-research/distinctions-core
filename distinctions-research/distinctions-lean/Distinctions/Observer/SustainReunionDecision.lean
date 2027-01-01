module

public import Distinctions.Observer.SustainTrip
public import Distinctions.Observer.SustainReunion

@[expose] public section

/-!
# A decision one column before the return

The intervention hypothesis supplies one equality per power-of-two
distance. The accumulated fault parity and the measured discrepancy
differ by the same bit at every such scale. A completed wait fixes
that bit. Separately, the neighbor recurrence rules out a first
diversion at every third distance.
-/

namespace Distinctions.Observer.Reunion.Decision
open WitnessTurn.Route

/-- Omission positions are 1 through d−1. Neither endpoint is charged. -/
def parity (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => parity f n ^^ f (n+1)

/-- XOR of positions s through 2s−1. -/
def block (f : ℕ → Bool) (s : ℕ) : Bool :=
  parity f (2*s-1) ^^ parity f (s-1)

/-- The scale tests after the outward flight and wait. Each has two
return readings and one interval of omitted pulses. -/
def Tests (d : ℕ) (r f : ℕ → Bool) : Prop :=
  ∀ n : ℕ, 2^(n+1) ≤ d →
    (r (d-2^n) ^^ r (d-2^(n+1))) = block f (2^n)

variable {d : ℕ} {r f : ℕ → Bool}

theorem telescope (h : Tests d r f) (n : ℕ) (le : 2^n ≤ d) :
    (r (d-1) ^^ r (d-2^n)) = parity f (2^n-1) := by
  induction n with
  | zero => exact Bool.xor_self _
  | succ n ih =>
    have a := h n le
    have b := ih (by rw [pow_succ] at le; omega)
    unfold block at a
    rw [Nat.mul_comm 2,← pow_succ] at a
    exact (show ∀ x y z p q : Bool, (x ^^ y) = p → (y ^^ z) = (q ^^ p) →
      (x ^^ z) = q by decide) _ _ _ _ _ b a

/-- The observer at distance one sees the parity of every omitted pulse.
Earlier diversions may keep a particular traveler from this observer. -/
theorem verdict (h : Tests d r f) (end_wait : r 0 = false) (scale : ∃ n : ℕ, d = 2^n) :
    r (d-1) = parity f (d-1) := by
  obtain ⟨n,rfl⟩ := scale
  simpa only [Nat.sub_self,end_wait,Bool.xor_false] using telescope h n le_rfl

theorem repeat_even (h : Tests d r f) (end_wait : r 0 = false)
    (scale : ∃ n : ℕ, d = 2^n) (repeat_ok : r (d-1) = false) :
    parity f (d-1) = false :=
  (verdict h end_wait scale).symm.trans repeat_ok

/-- At a single nonempty scale block an odd number of faults forces
at least one of the two named discrepancies. -/
theorem detect (h : Tests d r f) (n : ℕ) (le : 2^(n+1) ≤ d)
    (odd : block f (2^n) = true) :
    r (d-2^n) ≠ r (d-2^(n+1)) := by
  intro same
  have test := h n le
  rw [same,Bool.xor_self,odd] at test
  contradiction

/-- Earlier parts of the second route all agree with the target.
Here e is the parity difference from that target on the whole window. -/
structure Prefix (e : Field) (d : ℕ) : Prop where
  law : Law e d
  quiet : ∀ t, t ≤ 2*d → e 0 t = false
  far : ∀ j, j ≤ d → e j (2*d+j) = false

variable {e : Field}

/-- If every earlier comparison was straight, a return at a distance
divisible by three cannot divert the traveler. -/
theorem dependent (p : Prefix e d) {j : ℕ} (hj : j ≤ d)
    (same : (d-j)%3 = 0) (prior : ∀ i, i < j → e i 0 = false) :
    e j 0 = false := by
  have m : Trip.Mirror (e 0) (2*d) :=
    ⟨fun i k a => (p.quiet i (by omega)).trans (p.quiet k (by omega)).symm,
      fun i a => p.quiet i (by omega)⟩
  have h := Trip.forced (k := j) (m := (2*d+j)/3) (r := (2*d+j)/3-j)
    (fun k hk => p.law k (by omega)) m (by omega) (by omega)
    (fun k hk => (prior k hk).trans (p.far k (by omega)).symm)
  exact h.trans (p.far j hj)

/-- It suffices to check the return at distances other than multiples
of three, in precisely the order the traveler sees them. -/
theorem order (p : Prefix e d) (n : ℕ) (le : n ≤ d)
    (pass : ∀ i, 0 < i → i ≤ n → (d-i)%3 ≠ 0 → e i 0 = false) :
    ∀ i, i ≤ n → e i 0 = false := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases z : i = 0
    · subst i
      exact p.quiet 0 (by omega)
    by_cases same : (d-i)%3 = 0
    · exact dependent p (by omega) same (fun k hk => ih k hk (by omega))
    exact pass i (by omega) hi same

/-- A timing statement about the physical test. Under a continuing
prefix the only possibly decisive untested return is the last interior
one. The final turn itself adds no new opportunity to leave. -/
theorem closing (p : Prefix e d) (h : Tests d (fun j => e j 0) f)
    (scale : ∃ n : ℕ, d = 2^n)
    (prior : ∀ i, 0 < i → i < d-1 → (d-i)%3 ≠ 0 → e i 0 = false) :
    (∀ i, i ≤ d → e i 0 = false) ↔ parity f (d-1) = false := by
  have v : e (d-1) 0 = parity f (d-1) := verdict h (p.quiet 0 (by omega)) scale
  refine ⟨fun done => v.symm.trans (done _ (by omega)),fun even => order p d le_rfl ?_⟩
  intro i pos le nz
  by_cases last : i = d-1
  · exact last.symm ▸ v.trans even
  exact prior i pos (by omega) nz

end Distinctions.Observer.Reunion.Decision
