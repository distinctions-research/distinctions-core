module

public import Std

@[expose] public section

/-!
# One terminal query on two persistent slots

Assume the same two logical qubit slots survive every passage and each
passage acts only on that pair by B = F U± = (F ± iI)/√2. Here F exchanges
the slots. We read a single uniformly random side once in the launch basis.
The other input is independently tracial, represented by equal weights on
the two basis states. No passage count, phase sign or side information is
an input to the readout. Even the phase sign may vary by passage for a
fixed exogenous schedule.

Amplitudes are Gaussian integers with the common factor (√2)⁻¹ suppressed
at every passage. Squared weights therefore acquire a factor of two. The
proof counts the two sides jointly, so it needs no averaging over passage
counts. It assumes the geometry, slot identity, gate and supply of a mixed
input. It establishes neither their formation nor repeated nondestructive
access to an unknown state.
-/

namespace Distinctions.Observer.RallyCarriers

abbrev Amp := Int × Int
abbrev PairState := Bool → Bool → Amp

def energy (u : Amp) : Int := u.1 * u.1 + u.2 * u.2

/-- The output at a basis string with input amplitude u and exchanged
amplitude v is v ± i u, before common normalization. -/
def scatter (sign : Bool) (u v : Amp) : Amp :=
  if sign then (v.1 + -u.2, v.2 + u.1) else (v.1 + u.2, v.2 + -u.1)

def gate (sign : Bool) (ψ : PairState) : PairState :=
  fun x y => scatter sign (ψ x y) (ψ y x)

theorem orbit_energy (sign : Bool) (u v : Amp) :
    energy (scatter sign u v) + energy (scatter sign v u) =
    2 * (energy u + energy v) := by
  cases sign <;> simp only [energy, scatter, if_true, Bool.false_eq_true, if_false,
    Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm] <;> omega

theorem equal_energy (sign : Bool) (u : Amp) :
    energy (scatter sign u u) = 2 * energy u := by
  have := orbit_energy sign u u
  omega

def mass (ψ : PairState) :=
  energy (ψ false false) + energy (ψ false true) +
  energy (ψ true false) + energy (ψ true true)

/-- Unnormalized sum of the success weights for reading left or reading
right. The denominator is twice the mass. -/
def hits (s : Bool) (ψ : PairState) :=
  energy (ψ s false) + energy (ψ s true) + energy (ψ false s) + energy (ψ true s)

theorem mass_gate (sign : Bool) (ψ : PairState) : mass (gate sign ψ) = 2 * mass ψ := by
  simp only [mass, gate, equal_energy]
  have := orbit_energy sign (ψ false true) (ψ true false)
  omega

theorem hits_gate (s sign : Bool) (ψ : PairState) :
    hits s (gate sign ψ) = 2 * hits s ψ := by
  have := orbit_energy sign (ψ false true) (ψ true false)
  cases s <;> simp only [hits, gate, equal_energy] <;> omega

def evolve (ψ : PairState) : List Bool → PairState
  | [] => ψ
  | sign :: signs => evolve (gate sign ψ) signs

theorem terminal (s : Bool) (signs : List Bool) (ψ : PairState) :
    mass (evolve ψ signs) = 2 ^ signs.length * mass ψ ∧
    hits s (evolve ψ signs) = 2 ^ signs.length * hits s ψ := by
  induction signs generalizing ψ with
  | nil => simp [evolve]
  | cons h t ih =>
    obtain ⟨hm,hh⟩ := ih (gate h ψ)
    simp only [evolve, hm, hh, mass_gate, hits_gate, List.length_cons, Int.pow_succ, Int.mul_assoc,
      and_self]

/-- The chosen launch side stores s. The second sign will be mixed fairly. -/
def basis (left s r : Bool) : PairState := fun x y =>
  if (x,y) = (if left then (s,r) else (r,s)) then (1,0) else (0,0)

theorem launch (left s : Bool) :
    mass (basis left s false) + mass (basis left s true) = 2 ∧
    hits s (basis left s false) + hits s (basis left s true) = 3 := by
  cases left <;> cases s <;> decide

/-- Exact success fraction 3/4, separately for each sign, launch side and
finite passage schedule. The second equality records the positive denominator. -/
theorem fair_side (left s : Bool) (signs : List Bool) :
    let out := fun r => evolve (basis left s r) signs
    hits s (out false) + hits s (out true) = 2 ^ signs.length * 3 ∧
    2 * (mass (out false) + mass (out true)) = 2 ^ signs.length * 4 := by
  dsimp only
  rw [(terminal s signs _).2, (terminal s signs _).2,
    (terminal s signs _).1, (terminal s signs _).1,
    ← Int.mul_add, ← Int.mul_add, (launch left s).1, (launch left s).2]
  constructor
  · rfl
  · omega

end Distinctions.Observer.RallyCarriers
