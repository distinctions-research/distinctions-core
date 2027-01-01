module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# A successor's readiness tests and exact moves

Suppose every component of a move commutes with the present and previous
readiness tests. A wrong job exposes a single missed route to its present
test. That component must then be dark at both times. Commutation also
preserves the orthogonal complement of the common kernel, so it suffices
that a missed route have no dark part. No independence among suppliers
or factorization of the receiver is used.

The branches below include their amplitudes. We keep the norm bound on
the selected branch separate from the argument about missed branches.
-/

noncomputable section

namespace Distinctions.Observer.Successor

open Finset

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y

/-- Orthogonality to the common kernel of the two tests. -/
def Live (P B : E →ₗ[𝕜] E) (x : E) : Prop :=
  ∀ y, P y = 0 → B y = 0 → ⟪x, y⟫ = 0

section Service

variable (P B : E →ₗ[𝕜] E) (U : E ≃ₗᵢ[𝕜] E)

/-- Two consecutive negative tests remain negative under free evolution
when the stroke satisfies a quadratic recurrence. -/
theorem dark_orbit {c : 𝕜} (stroke : ∀ z, U z + U.symm z = c • z)
    (previous : ∀ z, B z = U (P (U.symm z))) {y : E}
    (hp : P y = 0) (hb : B y = 0) (n : ℕ) :
    P (U^[n] y) = 0 ∧ B (U^[n] y) = 0 := by
  induction n with
  | zero => exact ⟨hp, hb⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have old : P (U.symm (U^[n] y)) = 0 := by
      apply U.injective
      rw [← previous, ih.2, map_zero]
    constructor
    · rw [eq_sub_of_add_eq (stroke _), map_sub, map_smul, ih.1, old, smul_zero, sub_zero]
    · rw [previous, U.symm_apply_apply, ih.1, map_zero]

/-- Begin with the present test and then alternate free strokes and tests.
The surviving vector is unnormalized. -/
def survivor (x : E) (n : ℕ) : E :=
  (fun z => U z - P (U z))^[n] (x - P x)

/-- Arbitrarily small survival on this one input excludes its entire
dark component. No lower bound on the probability of a single hit is used. -/
theorem live_of_eventual {c : 𝕜} (stroke : ∀ z, U z + U.symm z = c • z)
    (previous : ∀ z, B z = U (P (U.symm z))) (symm : P.IsSymmetric) {x : E}
    (eventual : ∀ ε : ℝ, 0 < ε → ∃ n, ‖survivor P U x n‖ < ε) : Live P B x := by
  intro y hp hb
  have dark := dark_orbit P B U stroke previous hp hb
  have overlap (n : ℕ) : ⟪survivor P U x n, U^[n] y⟫ = ⟪x, y⟫ := by
    induction n with
    | zero =>
      change ⟪x - P x, y⟫ = _
      rw [inner_sub_left, symm, hp, inner_zero_right, sub_zero]
    | succ n ih =>
      have hn := (dark (n + 1)).1
      rw [Function.iterate_succ_apply'] at hn
      have step : survivor P U x (n + 1) = U (survivor P U x n) - P (U (survivor P U x n)) :=
        Function.iterate_succ_apply' _ _ _
      rw [step, Function.iterate_succ_apply', inner_sub_left, symm, hn,
        inner_zero_right, sub_zero, U.inner_map_map, ih]
  have unit (n : ℕ) : ‖U^[n] y‖ = ‖y‖ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', U.norm_map, ih]
  by_cases hy : y = 0
  · rw [hy, inner_zero_right]
  by_contra h
  have pos := norm_pos_iff.mpr hy
  obtain ⟨n, hn⟩ := eventual _ (div_pos (norm_pos_iff.mpr h) pos)
  have lower := norm_inner_le_norm (𝕜 := 𝕜) (survivor P U x n) (U^[n] y)
  rw [overlap, unit] at lower
  exact (not_lt_of_ge lower) ((lt_div_iff₀ pos).mp hn)

end Service

section Adjoint

variable [FiniteDimensional 𝕜 E]

theorem adjoint_preserves_kernel {K P : E →ₗ[𝕜] E} (symm : P.IsSymmetric)
    (comm : ∀ x, K (P x) = P (K x)) {y : E} (hy : P y = 0) :
    P (LinearMap.adjoint K y) = 0 := by
  refine ext_inner_left 𝕜 fun x => ?_
  rw [← symm, LinearMap.adjoint_inner_right, comm, symm, hy, inner_zero_right, inner_zero_right]

/-- The two tests need not commute with each other. -/
theorem live_map {K P B : E →ₗ[𝕜] E} (p : P.IsSymmetric) (b : B.IsSymmetric)
    (now : ∀ x, K (P x) = P (K x)) (past : ∀ x, K (B x) = B (K x))
    {x : E} (hx : Live P B x) : Live P B (K x) := by
  intro y hp hb
  rw [← LinearMap.adjoint_inner_right]
  exact hx _ (adjoint_preserves_kernel p now hp) (adjoint_preserves_kernel b past hb)

end Adjoint

variable {ι : Type*}

/-- The present test of each supplier detects no other route. On a miss
its own previous test was negative. Only these cross-route conditions and
the absence of a dark part concern the input hardware. -/
structure Launch (𝕜 ι E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] where
  now : ι → E →ₗ[𝕜] E
  past : ι → E →ₗ[𝕜] E
  miss : ι → E
  selected : ι → E
  now_symm : ∀ r, (now r).IsSymmetric
  past_symm : ∀ r, (past r).IsSymmetric
  other_miss : ∀ r j, r ≠ j → now r (miss j) = 0
  other_selected : ∀ r j, r ≠ j → now r (selected j) = 0
  negative : ∀ r, past r (miss r) = 0
  live : ∀ r, Live (now r) (past r) (miss r)

/-- Build the launch from one free stroke on each missed branch. The
pre-stroke state is initially unready. Eventual service is tested only
counterfactually, starting with the first test after that stroke. -/
def Launch.ofEventual (P : ι → E →ₗ[𝕜] E) (U : ι → E ≃ₗᵢ[𝕜] E)
    (initial selected : ι → E) (c : ι → 𝕜)
    (symm : ∀ r, (P r).IsSymmetric)
    (stroke : ∀ r x, U r x + (U r).symm x = c r • x)
    (unready : ∀ r, P r (initial r) = 0)
    (miss_other : ∀ r j, r ≠ j → P r (U j (initial j)) = 0)
    (selected_other : ∀ r j, r ≠ j → P r (selected j) = 0)
    (eventual : ∀ r (ε : ℝ), 0 < ε →
      ∃ n, ‖survivor (P r) (U r) (U r (initial r)) n‖ < ε) : Launch 𝕜 ι E where
  now := P
  past r := (U r).toLinearEquiv.toLinearMap ∘ₗ P r ∘ₗ (U r).symm.toLinearEquiv.toLinearMap
  miss r := U r (initial r)
  selected := selected
  now_symm := symm
  past_symm := by
    intro r x y
    change ⟪U r (P r ((U r).symm x)), y⟫ = ⟪x, U r (P r ((U r).symm y))⟫
    rw [(U r).inner_map_eq_flip, symm r, (U r).symm.inner_map_eq_flip]
    rfl
  other_miss := miss_other
  other_selected := selected_other
  negative := by
    intro r
    change U r (P r ((U r).symm (U r (initial r)))) = 0
    rw [(U r).symm_apply_apply, unready, map_zero]
  live r := live_of_eventual (P r) _ (U r) (stroke r) (fun _ => rfl) (symm r) (eventual r)

variable [Fintype ι] [DecidableEq ι] (L : Launch 𝕜 ι E)

def signal (j : ι) : E := L.selected j + ∑ r ∈ univ.erase j, L.miss r

theorem isolate {r j : ι} (hrj : r ≠ j) :
    L.now r (signal L j) = L.now r (L.miss r) := by
  rw [signal, map_add, L.other_selected r j hrj, zero_add, map_sum]
  exact sum_eq_single_of_mem r (mem_erase.mpr ⟨hrj, mem_univ _⟩)
    (fun k _ hkr => L.other_miss r k hkr.symm)

variable [FiniteDimensional 𝕜 E]

/-- With a third job available, zero error forces each individual
component of the move to annihilate the missed route. Only commutation
with the two tests of that supplier is required. -/
theorem missed_zero (many : 3 ≤ Fintype.card ι) {i : ι} (r : ι)
    (K : E →ₗ[𝕜] E) (now : ∀ x, K (L.now r x) = L.now r (K x))
    (past : ∀ x, K (L.past r x) = L.past r (K x))
    (wrong : ∀ j, i ≠ j → K (signal L j) = 0) :
    K (L.miss r) = 0 := by
  obtain ⟨j, hj, hjr⟩ := exists_mem_ne (s := univ.erase i) (by
    rw [card_erase_of_mem (mem_univ i), card_univ]
    omega) r
  have dark : L.now r (K (L.miss r)) = 0 := by
    rw [← now, ← isolate L hjr.symm, now, wrong j (mem_erase.mp hj).1.symm, map_zero]
  have before : L.past r (K (L.miss r)) = 0 := by
    rw [← past, L.negative, map_zero]
  exact (inner_self_eq_zero (𝕜 := 𝕜)).mp
    (live_map (L.now_symm r) (L.past_symm r) now past (L.live r) _ dark before)

/-- All usable movement comes from the selected branch. -/
theorem move_eq_selected (many : 3 ≤ Fintype.card ι) (i : ι)
    (K : E →ₗ[𝕜] E) (now : ∀ j x, K (L.now j x) = L.now j (K x))
    (past : ∀ j x, K (L.past j x) = L.past j (K x))
    (wrong : ∀ j, i ≠ j → K (signal L j) = 0) :
    K (signal L i) = K (L.selected i) := by
  rw [signal, map_add, map_sum, add_eq_left]
  exact sum_eq_zero fun r _ => missed_zero L many r K (now r) (past r) wrong

/-- One move outcome can have many components. Only their total squared
norm must be contractive. A balanced selected branch gives the bound 1/p. -/
theorem success_bound (many : 3 ≤ Fintype.card ι) (i : ι)
    {κ : Type*} [Fintype κ] (K : κ → E →ₗ[𝕜] E)
    (now : ∀ a j x, K a (L.now j x) = L.now j (K a x))
    (past : ∀ a j x, K a (L.past j x) = L.past j (K a x))
    (wrong : ∀ j, i ≠ j → ∑ a, ‖K a (signal L j)‖ ^ 2 = 0)
    (contract : ∀ x, ∑ a, ‖K a x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (weight : ‖L.selected i‖ ^ 2 ≤ 1 / (Fintype.card ι : ℝ)) :
    ∑ a, ‖K a (signal L i)‖ ^ 2 ≤ 1 / (Fintype.card ι : ℝ) := by
  have hw (a : κ) (j : ι) (hij : i ≠ j) : K a (signal L j) = 0 := by
    have h := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
      (wrong j hij) a (mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  have eq (a : κ) := move_eq_selected L many i (K a) (now a) (past a) (hw a)
  simp_rw [eq]
  exact (contract _).trans weight

end Distinctions.Observer.Successor
