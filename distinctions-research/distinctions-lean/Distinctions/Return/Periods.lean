module

public import Distinctions.Return.Charge
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
# The limits of perfect survival

A phase-insensitive scalar channel cannot detect a unitary under
additive accounting. A sensitive meter with zero tolerance instead
forces periodicity and can rule out all elementary motion.
-/
noncomputable section
namespace Distinctions.Return
open Matrix FiniteMatrixQuantum
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {D : Op ι → ℝ} {d : ℂ → ℝ} {V : Op ι}

/-- Without a phase reference, even an arbitrary number of uses does
not help a meter obeying the cut and scalar accounting rules. -/
theorem channel_blind (hc : Cut D)
    (hp : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = 1) → D (diagonal z) = ∑ i, d (z i))
    (hn : d 1 = 0) (hs : ∀ z : ℂ, ‖z‖ = 1 → d z = d 1)
    (hw : Vᴴ * V = 1) : D V = 0 := by
  obtain ⟨U,z,hu,hz,he⟩ := unitary_diagonal V hw
  have hb : Uᴴ * V * U = diagonal z := by
    rw [he, ← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
  rw [← hc.frame hu hw, hb, hp z hz]
  exact Finset.sum_eq_zero fun i _ => no_reference hn hs _ (hz i)

/-- A scalar unitary used only as a channel acts identically. -/
theorem phase_channel (z : ℂ) (hz : ‖z‖ = 1) (x : ℂ) :
    z * x * star z = x := by
  rw [mul_comm z, mul_assoc, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hz]
  simp

theorem power_unitary (hv : Vᴴ * V = 1) (m : ℕ) : (V ^ m)ᴴ * V ^ m = 1 := by
  have h : Commute Vᴴ V := hv.trans (mul_eq_one_comm.mp hv).symm
  rw [conjTranspose_pow, ← h.mul_pow, hv, one_pow]

theorem Meter.periods (h : Meter D d) (hs : ∃ z : ℂ, ‖z‖ = 1 ∧ d z ≠ 0)
    (hv : Vᴴ * V = 1) (m : ℕ) : D (V ^ m) = 0 ↔ orderOf V ∣ m :=
  (h.rigid hs _ (power_unitary hv m)).trans orderOf_dvd_iff_pow_eq_one.symm

theorem Meter.perfect_family (h : Meter D d) (hs : ∃ z : ℂ, ‖z‖ = 1 ∧ d z ≠ 0)
    (hv : Vᴴ * V = 1) (M : Finset ℕ) (hg : M.gcd id = 1)
    (hp : ∀ m ∈ M, D (V ^ m) = 0) : V = 1 := by
  have hd : orderOf V ∣ M.gcd id :=
    Finset.dvd_gcd fun m hm => (h.periods hs hv m).mp (hp m hm)
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hg ▸ hd))

theorem Meter.perfect_pair (h : Meter D d) (hs : ∃ z : ℂ, ‖z‖ = 1 ∧ d z ≠ 0)
    (hv : Vᴴ * V = 1) {m n : ℕ} (hc : m.Coprime n)
    (hm : D (V ^ m) = 0) (hn : D (V ^ n) = 0) : V = 1 := by
  have hd := Nat.dvd_gcd ((h.periods hs hv m).mp hm) ((h.periods hs hv n).mp hn)
  rw [hc.gcd_eq_one] at hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

/-- Use the implicit Cayley relation, so no inverse is assumed. -/
theorem Meter.cayley_zero (h : Meter D d) (hs : ∃ z : ℂ, ‖z‖ = 1 ∧ d z ≠ 0)
    (hv : Vᴴ * V = 1) (M : Finset ℕ) (hg : M.gcd id = 1)
    (hp : ∀ m ∈ M, D (V ^ m) = 0)
    (L : Op ι) (hc : (1 + (Complex.I / 2) • L) * V = 1 - (Complex.I / 2) • L) :
    L = 0 := by
  rw [h.perfect_family hs hv M hg hp, mul_one, sub_eq_add_neg] at hc
  have he := add_left_cancel hc
  have hh : Complex.I • L = 0 := by
    rw [show Complex.I = Complex.I / 2 + Complex.I / 2 by ring, add_smul]
    exact eq_neg_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp hh).resolve_left Complex.I_ne_zero

end Distinctions.Return
