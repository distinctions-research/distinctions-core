module

public import Distinctions.Observer.PreservedTest
public import Distinctions.Observer.ThreeTests
public import Distinctions.Observer.Successor

@[expose] public section

/-!
# Three protected times cap exact transfer

The receiver can act globally. Its only preservation requirement is for
the marginal probabilities of the specified sharp tests at times 0, 1, 2.
The conclusion applies to any subset of its outputs designated as a move.
-/

namespace Distinctions.Observer.ProtectedReadout

open Finset ThreeTests PreservedTest Successor

variable {κ ι E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The current reader has to return the right probability for each
of three successive tests on every input in the model. -/
def Protects (K : κ → Module.End ℝ E) (S U P : Module.End ℝ E) : Prop :=
  ∀ n : ℕ, n ≤ 2 → Sharp (probe S U P n) ∧
    ∀ x, afterTest K (probe S U P n) x = ‖probe S U P n x‖ ^ 2

theorem backward {S U P : Module.End ℝ E} {c : ℝ}
    {K : κ → Module.End ℝ E} (tot : ∀ x, ∑ a, ‖K a x‖ ^ 2 = ‖x‖ ^ 2)
    (inv : U * S = 1) (rot : S + U = (2*c) • 1) (h : Protects K S U P) (a : κ) :
    Commute (K a) P ∧ Commute (K a) (S * P * U) := by
  have he (n : ℕ) (hn : n ≤ 2) : Commute (K a) (probe S U P n) := by
    obtain ⟨hs, ha⟩ := h n hn
    exact LinearMap.ext (commutes K hs tot ha a)
  have h0 : Commute (K a) P := by simpa using he 0 (by decide)
  exact ⟨h0, commute_previous P inv rot h0 (he 1 (by decide)) (he 2 le_rfl)⟩

variable [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]

/-- For p ≥ 3 routes, exact exclusion of wrong jobs leaves success at
most 1/p when the selected branch carries at most that weight. The launch
specifies the cross-route zeros and absence of a common dark component. -/
theorem protected_cap (L : Launch ℝ ι E) (many : 3 ≤ Fintype.card ι)
    (S U : ι → Module.End ℝ E) (c : ι → ℝ)
    (inv : ∀ r, U r * S r = 1) (rot : ∀ r, S r + U r = (2*c r) • 1)
    (past : ∀ r, L.past r = S r * L.now r * U r)
    (K : κ → Module.End ℝ E) (tot : ∀ x, ∑ a, ‖K a x‖ ^ 2 = ‖x‖ ^ 2)
    (h : ∀ r, Protects K (S r) (U r) (L.now r)) (i : ι) (s : Finset κ)
    (wrong : ∀ j, i ≠ j → ∑ a ∈ s, ‖K a (signal L j)‖ ^ 2 = 0)
    (weight : ‖L.selected i‖ ^ 2 ≤ 1 / (Fintype.card ι : ℝ)) :
    ∑ a ∈ s, ‖K a (signal L i)‖ ^ 2 ≤ 1 / (Fintype.card ι : ℝ) := by
  have hw (a : κ) (ha : a ∈ s) (j : ι) (hij : i ≠ j) : K a (signal L j) = 0 := by
    have hz := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp (wrong j hij) a ha
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  have he (a : κ) (ha : a ∈ s) : K a (signal L i) = K a (L.selected i) := by
    have hb (r : ι) := backward tot (inv r) (rot r) (h r) a
    refine move_eq_selected L many i (K a) ?_ ?_ (hw a ha)
    · exact fun r x => DFunLike.congr_fun (hb r).1.eq x
    · intro r x
      rw [past]
      exact DFunLike.congr_fun (hb r).2.eq x
  rw [sum_congr rfl (fun a ha => congrArg (fun x : E => ‖x‖ ^ 2) (he a ha))]
  refine le_trans ?_ weight
  rw [← tot]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

end Distinctions.Observer.ProtectedReadout
