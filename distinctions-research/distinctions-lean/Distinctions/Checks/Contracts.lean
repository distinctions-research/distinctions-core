module

public import Distinctions.Memory.Selection
public import Distinctions.Return.Charge
public import Distinctions.Capacity.Reconstruction

@[expose] public section

/-!
# Public contract checks

Each example restates an intended application independently of the
proof. Adding an extra hypothesis to a public result breaks this build.
-/

noncomputable section
namespace Distinctions.Checks
section Memory
open Memory Memory.Branch FiniteMatrixQuantum Module
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H} (P : Registration D) {S : Set (Memory.Branch.Op J)}

example (h : P.Spectator S) (hd : 2 ≤ finrank ℝ K.Dir)
    {R : Reader D} (hR : P.access.available R) {x y : V} (hx : x ∈ K.K) (hy : y ∈ K.K)
    (hr : R.pointer x = R.r) (hs : R.pointer y = R.s)
    (ht : D.left (R.run x) ≠ D.left (R.run y)) : finrank ℝ K.Dir = 3 :=
  P.dimension_three h hd hR hx hy hr hs ht

example (h : P.Spectator S) (hd : 2 ≤ finrank ℝ K.Dir)
    {R : Reader D} (hR : P.access.available R) {x y : V} (hx : x ∈ K.K) (hy : y ∈ K.K)
    (hr : R.pointer x = R.r) (hs : R.pointer y = R.s)
    (ht : D.left (R.run x) ≠ D.left (R.run y)) :
    ∃ (Q : BallChart K) (U : K.Coords ≃ₗᵢ[ℝ] Bloch.Space),
      (∀ z, Q.state z ∈ K.K ↔ Density (Bloch.rho (U z))) ∧
      (∀ A : Qubit, Density A → ∃! z, Q.state z ∈ K.K ∧ Bloch.rho (U z) = A) ∧
      ∀ n : K.Coords, ‖n‖ = 1 →
        ∃ R : Reader D, P.access.available R ∧ P.access.binary R.effect ∧
          ∀ z, R.effect (Q.state z) = mean (Bloch.rho (U z)) (Bloch.rho (U n)) :=
  P.qubit h hd hR hx hy hr hs ht

end Memory

section Response
open Capacity
example {ι : Type*} {T : ι → ι → ℝ} :
    (∃ μ, Balanced T μ) ↔ Reciprocal T ∧ Conservative (Active T) (gain T) :=
  reconstruct_iff

open Return Matrix FiniteMatrixQuantum
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The return law applies to a routed amplitude with *any* fixed form.
Neither a trace expression for D nor a supplied diagonalization is needed. -/
example {E : Type} [AddCommGroup E] [Module ℂ E]
    (q : E →ₛₗ[starRingEnd ℂ] E →ₗ[ℂ] ℂ) (x y : E) (D : Op ι → ℝ)
    (hc : Cut D)
    (hp : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = 1) →
      D (diagonal z) = ∑ i, (q (x + z i • y) (x + z i • y)).re)
    (he : (q (x + y) (x + y)).re = 0)
    (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ (q (x + z • y) (x + z • y)).re) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ W : Op ι, Wᴴ * W = 1 →
      D W = c * ((Fintype.card ι : ℝ) - W.trace.re) := by
  have h : Meter D (fun z => (q (x + z • y) (x + z • y)).re) :=
    ⟨hc, hp, oneUse_of_amp q x y, by simpa using he, hn⟩
  obtain ⟨c,hc,_,hD⟩ := h.classify
  exact ⟨c,hc,hD⟩

end Response
end Distinctions.Checks
