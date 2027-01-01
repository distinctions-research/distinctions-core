module

public import Distinctions.Cones.DoubleProtocol

@[expose] public section

/-!
# Reliability of finite serial receivers

The protocol here physically realizes each single or double use and passes
a binary record between sites. Its optimum matches the upper relaxation
that allows an arbitrary stochastic binary channel at every repeated link.
The result leaves open the converse for interleaved coherent protocols.
-/

noncomputable section
namespace Distinctions.Cones.Cut
open Matrix FiniteMatrixQuantum Physics

variable {h T : ℕ} {A : Fin h → Blocks}

/-- One sorted list gives all serial optima including the perfect regime. -/
theorem serial_formula (ha : ∀ i, Lift (A i)) :
    ∃ (c : Fin h → ℝ) (σ : Equiv.Perm (Fin h)) (a : ℕ → ℝ),
      (∀ i, IsGreatest (values (A i)) (c i)) ∧ Monotone (c ∘ σ) ∧
      (∀ i : Fin h, a (i.val + 1) = c (σ i)) ∧
      ∀ T, h ≤ T → IsGreatest (implemented A T) (∏ r ∈ Finset.Icc (T-h+1) h, a r) := by
  choose c hc using fun i => capacity_exists (A i)
  have hu (i) : c i ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨hl,hh⟩ := capacity_interval (ha i) (hc i)
    exact ⟨by linarith,hh⟩
  obtain ⟨σ,a,hs,ha',hm⟩ := relay_formula hu
  exact ⟨c,σ,a,hc,hs,ha',fun t ht => implemented_max ha hc (hm t ht)⟩

/-- Exact certainty threshold in the reverse direction, including T < h. -/
theorem serial_certainty :
    1 ∈ implemented (fun _ : Fin h => backwards directional) T ↔ 2*h ≤ T := by
  constructor
  · intro hi
    have ht : h ≤ T := by
      obtain ⟨n,_,hn,_⟩ := hi
      have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hn.1 i)
      simpa using hl.trans hn.2
    by_contra hlt
    have hs : (1/2:ℝ)^(2*h-T) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact (not_lt.mpr ((implemented_directional ht).2.2 hi)) hs
  · intro ht
    simpa [Nat.sub_eq_zero_of_le ht] using
      (implemented_directional (h := h) (T := T) (by omega)).2.1

end Distinctions.Cones.Cut
