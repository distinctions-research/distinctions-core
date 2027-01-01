module

public import Distinctions.Cones.Double
public import Distinctions.Cones.Capacity

@[expose] public section

/-!
# Realizing measured relay protocols using the two-use circuit

For an allocated link with at least two uses, an arbitrary binary channel
is implementable. One can absorb all output randomization into the final
binary observable. Consequently the measured-chain optimization is
unchanged when every link must have a concrete matrix implementation.
-/

noncomputable section
namespace Distinctions.Cones.Cut
open Matrix FiniteMatrixQuantum Physics
open scoped ComplexOrder

/-- The circuit first writes the bit to the target and then uses a
single local unitary to encode it for the return path. -/
def ViaTarget (A : Blocks) (c : Channel) : Prop :=
  ∃ (E : Qubit) (T : Op R), Eᴴ * E = 1 ∧ Binary T ∧
    c.p = (1 + mean (doubleOut A E 0) T) / 2 ∧ c.q = (1 + mean (doubleOut A E 1) T) / 2

private theorem scale_psd {X : Op R} (hx : X.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    (a • X).PosSemidef := by
  have h := hx.conjTranspose_mul_mul_same (Real.sqrt a • (1 : Op R))
  rwa [conjTranspose_smul, conjTranspose_one, star_trivial, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, smul_smul, Real.mul_self_sqrt ha] at h

def randomize (c : Channel) (T : Op R) :=
  (c.p + c.q - 1) • (1 : Op R) + (c.p - c.q) • T

theorem randomize_binary (c : Channel) {T : Op R} (ht : Binary T) :
    Binary (randomize c T) := by
  constructor
  · have h : 1 + randomize c T = c.p • (1 + T) + c.q • (1 - T) := by
      simp only [randomize, sub_smul, add_smul, one_smul, smul_add, smul_sub]
      abel
    rw [h]
    exact (scale_psd ht.plus c.hp.1).add (scale_psd ht.minus c.hq.1)
  · have h : 1 - randomize c T = (1 - c.p) • (1 + T) + (1 - c.q) • (1 - T) := by
      simp only [randomize, sub_smul, add_smul, one_smul, smul_add, smul_sub]
      abel
    rw [h]
    exact (scale_psd ht.plus (sub_nonneg.mpr c.hp.2)).add
      (scale_psd ht.minus (sub_nonneg.mpr c.hq.2))

/-- Every stochastic binary channel is available from two uses of the
same lift. This includes the identity channel `perfect`. -/
theorem two_use_channel {A : Blocks} (h : Lift A) (c : Channel) : ViaTarget A c := by
  obtain ⟨E, T, he, ht, _, h0, h1⟩ := double_certified h
  refine ⟨E, randomize c T, he, randomize_binary c ht, ?_, ?_⟩
  · rw [randomize, mean_add, mean_smul, mean_smul, (double_density h he 0).mean_one, h0]
    ring
  · rw [randomize, mean_add, mean_smul, mean_smul, (double_density h he 1).mean_one, h1]
    ring

variable {h T : ℕ} {A : Fin h → Blocks} {c : Fin h → ℝ}

/-- Every link now witnesses either the single-use circuit or the
two-use target circuit. No slot may consume more than two uses. -/
def implemented (A : Fin h → Blocks) (T : ℕ) : Set ℝ :=
  {r | ∃ (n : Fin h → ℕ) (C : Fin h → Channel), Feasible T n ∧
    (∀ i, (n i = 1 ∧ OneUse (A i) (C i)) ∨ (n i = 2 ∧ ViaTarget (A i) (C i))) ∧
    |run (List.ofFn C) 1 - run (List.ofFn C) 0| = r}

theorem implemented_eq (ha : ∀ i, Lift (A i)) (T : ℕ) :
    implemented A T = protocols A T := by
  ext r
  constructor
  · rintro ⟨n, C, hn, hc, he⟩
    refine ⟨n, C, hn, ?_, he⟩
    intro i hi
    rcases hc i with h1 | h2
    · exact h1.2
    · exact absurd (hi.symm.trans h2.1) (by decide)
  · rintro ⟨n, C, hn, hc, he⟩
    let m (i : Fin h) := min (n i) 2
    have hm : Feasible T m := by
      exact ⟨fun i => le_min (hn.1 i) (by decide),
        (Finset.sum_le_sum (s := Finset.univ) (f := m) (fun i _ => min_le_left (n i) 2)).trans hn.2⟩
    refine ⟨m, C, hm, ?_, he⟩
    intro i
    by_cases hi : n i = 1
    · exact Or.inl ⟨by simp [m, hi], hc i hi⟩
    · have hpos := hn.1 i
      exact Or.inr ⟨by unfold m; omega, two_use_channel (ha i) _⟩

theorem implemented_max (ha : ∀ i, Lift (A i)) (hc : ∀ i, IsGreatest (values (A i)) (c i))
    {r : ℝ} (hmax : IsGreatest (distances T c) r) : IsGreatest (implemented A T) r := by
  rw [implemented_eq ha T]
  exact protocol_max ha hc hmax

theorem implemented_directional (ht : h ≤ T) :
    IsGreatest (implemented (fun _ : Fin h => directional) T) 1 ∧
    IsGreatest (implemented (fun _ : Fin h => backwards directional) T) ((1/2)^(2*h-T)) := by
  rw [implemented_eq (fun _ => directional_lift),
    implemented_eq (fun _ => reverse_lift directional_lift)]
  exact directional_records ht

/-- Exact heterogeneous optimum when every channel has a circuit witness. -/
theorem implemented_chain (ha : ∀ i, Lift (A i)) (ht : h ≤ T) :
    ∃ (v : Fin h → ℝ) (s : Finset (Fin h)), (∀ i, IsGreatest (values (A i)) (v i)) ∧
      s.card = 2*h-T ∧ Strongest v s ∧ IsGreatest (implemented A T) (∏ i ∈ s, v i) := by
  rw [implemented_eq ha]
  exact measured_chain A ha ht

/-- Sharp worst-case profile for the measured relay with explicit circuits. -/
theorem implemented_profile (ht : h ≤ T) :
    IsLeast {r | ∃ L : Fin h → Blocks, (∀ i, Lift (L i)) ∧ IsGreatest (implemented L T) r}
      ((1/2 : ℝ)^(2*h-T)) := by
  refine ⟨⟨fun _ => backwards directional, fun _ => reverse_lift directional_lift,
    (implemented_directional ht).2⟩, ?_⟩
  rintro r ⟨L, hl, hr⟩
  rw [implemented_eq hl] at hr
  exact (measured_profile ht).2 ⟨L, hl, hr⟩

end Distinctions.Cones.Cut
