module

public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Turnover in one multiplicity space

Of m copies, a are ready. Each visit contributes a quarter turn
when ready. An accepted orbit must collect one turn modulo four
and every label must return.

For six visits, first try all floor(m/6) cycles. The remainder
can be paired if it has at least as many failures as successes.
Otherwise release one cycle. This gives an eleven-copy bound and
maximizes accepted dimension in this family of packings.
-/

namespace Distinctions.Observer.EncounterCycle

structure Five where
  blocks : ℕ
  fixed : ℕ
  idle : ℕ

def Five.total (p : Five) := 5*p.blocks + p.fixed + p.idle
def Five.enabled (p : Five) := p.blocks + p.fixed

def five (m a : ℕ) : Five :=
  let k := min a ((m-a)/4)
  ⟨k,a-k,m-a-4*k⟩

theorem five_counts {m a : ℕ} (h : a ≤ m) :
    (five m a).total = m ∧ (five m a).enabled = a := by
  simp only [Five.total,Five.enabled,five]
  omega

theorem five_error (m a : ℕ) :
    m-5*a ≤ (five m a).idle ∧ (five m a).idle ≤ m-5*a+3 := by
  simp only [five]
  omega

theorem five_best (p : Five) :
    (five p.total p.enabled).idle ≤ p.idle := by
  simp only [five,Five.total,Five.enabled]
  omega

theorem accounting {m a : ℕ} (h : a ≤ m) :
    5*a + (five m a).idle = m + 4*(five m a).fixed := by
  simp only [five]
  omega

/-- Counts of one-ready six-cycles, five-ready six-cycles,
transpositions with one ready position, and fixed failures. -/
structure Six where
  one : ℕ
  many : ℕ
  pairs : ℕ
  idle : ℕ

def Six.good (p : Six) := 6*(p.one + p.many)
def Six.bad (p : Six) := 2*p.pairs+p.idle
def Six.total (p : Six) := p.good+p.bad
def Six.enabled (p : Six) := p.one+5*p.many+p.pairs

def pack (m a c : ℕ) : Six :=
  let v := (a-c)/4
  let x := (a-c)%4
  ⟨c-v,v,x,m-6*c-2*x⟩

def fits (m a c : ℕ) : Prop :=
  c ≤ a ∧ (a-c)/4 ≤ c ∧ 6*c+2*((a-c)%4) ≤ m

instance (m a c : ℕ) : Decidable (fits m a c) := by unfold fits; infer_instance

theorem realization {m a c : ℕ} (h : fits m a c) :
    (pack m a c).enabled = a ∧ (pack m a c).total = m ∧
    (pack m a c).good = 6*c ∧ (pack m a c).pairs ≤ 3 := by
  simp only [pack,Six.enabled,Six.total,Six.good,Six.bad]
  unfold fits at h
  omega

/-- The remainder of the ready count after spending one per
cycle determines how few transpositions are possible. -/
theorem test (p : Six) (h : p.bad < 6) :
    fits p.total p.enabled (p.one+p.many) := by
  unfold fits Six.enabled Six.total Six.good Six.bad
  unfold Six.bad at h
  omega

def six (m a : ℕ) : Six :=
  if 6*a ≤ m then pack m a a
  else if fits m a (m/6) then pack m a (m/6)
  else if m < 12 then ⟨0,0,a,m-2*a⟩
  else pack m a (m/6-1)

theorem fallback {m a : ℕ} (h : 2*a ≤ m) (g : m < 6*a) (hm : 12 ≤ m) :
    fits m a (m/6-1) := by
  unfold fits
  omega

theorem six_counts {m a : ℕ} (h : 2*a ≤ m) :
    (six m a).total = m ∧ (six m a).enabled = a := by
  unfold six
  split
  next g =>
    have e := realization (show fits m a a by unfold fits; omega)
    exact ⟨e.2.1,e.1⟩
  next g =>
    split
    next f =>
      have e := realization f
      exact ⟨e.2.1,e.1⟩
    split
    · simp only [Six.total,Six.good,Six.bad,Six.enabled]; omega
    next hm =>
      have e := realization (fallback h (by omega) (by omega))
      exact ⟨e.2.1,e.1⟩

theorem six_error {m a : ℕ} (h : 2*a ≤ m) :
    m-6*a ≤ (six m a).bad ∧ (six m a).bad ≤ m-6*a+11 := by
  unfold six
  split
  · simp only [Six.bad,pack]; omega
  split
  · simp only [Six.bad,pack]; omega
  split
  · simp only [Six.bad]; omega
  · simp only [Six.bad,pack]; omega

theorem six_best (p : Six) (h : 2*p.enabled ≤ p.total) :
    (six p.total p.enabled).bad ≤ p.bad := by
  have ra : p.one+p.many ≤ p.enabled := by unfold Six.enabled; omega
  have rm : p.total = 6*(p.one+p.many)+p.bad := rfl
  unfold six
  split
  · simp only [pack,Six.bad]
    unfold Six.bad at rm
    omega
  split
  next yes =>
    unfold fits at yes
    simp only [pack,Six.bad]
    unfold Six.bad at rm
    omega
  next f =>
    have missed : p.one+p.many < p.total/6 := by
      by_cases hb : p.bad < 6
      · have eq : p.total/6=p.one+p.many := by omega
        rw [eq] at f
        exact False.elim (f (test p hb))
      · omega
    unfold Six.bad at rm
    split <;> simp only [pack,Six.bad] <;> omega

end Distinctions.Observer.EncounterCycle
