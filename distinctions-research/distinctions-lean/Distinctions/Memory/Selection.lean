module

public import Distinctions.Intertwiner.OrbitSpan
public import Distinctions.Dimension.TraceMotion
public import Distinctions.Dimension.Bloch
public import Distinctions.Fresh.OneParameter
public import Distinctions.Marginals.Motion
public import Distinctions.Marginals.Reciprocal

@[expose] public section

/-!
# Selection of three directions by a trace-leaving reader

The reader leaves two distinct residual states on opposite certain inputs.
The spectator condition and the registration laws suffice for the argument.
No chart, choice of Lie group, interaction velocity or matrix representation
appears among the extra hypotheses.
-/

noncomputable section
namespace Distinctions.Memory.Registration
open Filter Topology Module Branch Derivation FiniteMatrixQuantum

variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H} (P : Registration D) {S : Set (Branch.Op J)}

theorem dimension_three (h : P.Spectator S) (hd : 2 ≤ finrank ℝ K.Dir)
    {R : Reader D} (hR : P.access.available R) {x y : V} (hx : x ∈ K.K) (hy : y ∈ K.K)
    (hr : R.pointer x = R.r) (hs : R.pointer y = R.s)
    (ht : D.left (R.run x) ≠ D.left (R.run y)) : finrank ℝ K.Dir = 3 := by
  obtain ⟨Q⟩ := P.ball
  obtain ⟨F,hf,h₀,hadd,ha,hb,himp⟩ := P.trace_motion h hd hR hx hy hr hs ht
  let B := deriv (fun t => (P.controls.point (F t)).1) 0
  have hdF : HasDerivAt (fun t => (P.controls.point (F t)).1) B 0 :=
    (flow_diff P F hf h₀ hadd).hasDerivAt
  have hB : Generator H B := by
    refine ⟨_,?_,hdF,fun t z hz => (F t).val.fwd hz⟩
    rw [h₀]; rfl
  have hn := alpha_nonzero P Q hB F h₀ hadd hdF ha hb (himp.mono fun _ ht' => ht'.1)
  exact three_of_orbit P Q (P.first_wire h) hd F h₀ hdF hn
    (fun _ hA => alpha_skew D Q hA) (fun _ hA => reciprocity P Q R hd hA)

theorem bit_or_three (h : P.Spectator S)
    {R : Reader D} (hR : P.access.available R) {x y : V} (hx : x ∈ K.K) (hy : y ∈ K.K)
    (hr : R.pointer x = R.r) (hs : R.pointer y = R.s)
    (ht : D.left (R.run x) ≠ D.left (R.run y)) :
    finrank ℝ K.Dir = 1 ∨ finrank ℝ K.Dir = 3 := by
  by_cases hd : 2 ≤ finrank ℝ K.Dir
  · exact Or.inr (P.dimension_three h hd hR hx hy hr hs ht)
  have := P.two.anchor.2
  left
  omega

/-- Single-memory representation with attainable probabilities in every direction. -/
theorem qubit (h : P.Spectator S) (hd : 2 ≤ finrank ℝ K.Dir)
    {R : Reader D} (hR : P.access.available R) {x y : V} (hx : x ∈ K.K) (hy : y ∈ K.K)
    (hr : R.pointer x = R.r) (hs : R.pointer y = R.s)
    (ht : D.left (R.run x) ≠ D.left (R.run y)) :
    ∃ (Q : BallChart K) (U : K.Coords ≃ₗᵢ[ℝ] Bloch.Space),
      (∀ z, Q.state z ∈ K.K ↔ Density (Bloch.rho (U z))) ∧
      (∀ A : Qubit, Density A → ∃! z, Q.state z ∈ K.K ∧ Bloch.rho (U z) = A) ∧
      ∀ n : K.Coords, ‖n‖ = 1 →
        ∃ R : Reader D, P.access.available R ∧ P.access.binary R.effect ∧
          ∀ z, R.effect (Q.state z) = mean (Bloch.rho (U z)) (Bloch.rho (U n)) :=
  P.bloch (P.dimension_three h hd hR hx hy hr hs ht)

end Distinctions.Memory.Registration
