module

public import Distinctions.Memory.SmallSteps
public import Distinctions.Memory.RoundEffects
public import Distinctions.Memory.BranchReader

@[expose] public section

/-!
# Euclidean memory, sharp readout and physical transitivity

All affine dimensions get the same unit-ball and readout description.
The two endpoints of an interval cannot lie in a single connected orbit.
From dimension two onward, one connected group works for every accuracy
and every positive upper bound on the size of an individual adjustment.
-/
noncomputable section
namespace Distinctions.Memory.Registration
open Set Branch Module
open scoped RealInnerProductSpace
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H} (P : Registration D)

theorem small_stationary (M : LocalGroup P.attainable) {f : V → ℝ}
    (ha : ∀ z, AnalyticAt ℝ f z) (hi : ∀ g z, f (M.op g z) = f z) :
    Registry.Stationary P.access P.controls.controls f := by
  intro R hR x hx hr _ C F B h₀ hp hf hb
  rw [P.controls.range_controls] at hp
  obtain ⟨c,hc,horb,hd⟩ := P.tangent_curve M hR hx hr h₀ hp hf hb
  have he : f ∘ c = fun _ => f x := by
    funext t
    obtain ⟨g,hg⟩ := horb t
    exact (congrArg f hg).trans (hi g x)
  have h := (ha (c 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [hc,he] at h
  exact h.unique (hasDerivAt_const (0:ℝ) (f x))

theorem transitive_small (M : LocalGroup P.attainable) (hd : 2 ≤ finrank ℝ K.Dir)
    {x y : V} (hx : x ∈ K.K ∧ ¬K.Full x) (hy : y ∈ K.K ∧ ¬K.Full y) :
    ∃ g, M.op g x = y := by
  letI := P.controls.compact P.pairCompact
  obtain ⟨m,hm⟩ := P.two.anchor.1
  by_contra hn
  obtain ⟨f,ha,hx',hy',hi⟩ := M.separate x y hn
  exact hy' ((P.registry.boundary_constant P.compact hm hd ha (P.small_stationary M ha hi)
    hx hy).symm.trans hx')

def motions : LocalGroup P.attainable :=
  LocalGroup.ofClosed _ K P.compact P.attainable_channels.closed P.attainable_channels.unit
    P.attainable_channels.mul P.attainable_channels.valid

/-- The operator norm controls every input at the same time. This is
approximation by a finite word, with no reversibility premise on a step. -/
theorem approximate (g : P.motions.G) {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) :
    ∃ l : List (Op V), (∀ b ∈ l, b ∈ P.smallSteps d) ∧
      dist (P.motions.op g) l.prod < ε := by
  have h := (P.attainable_iff _).mp (P.motions.valid g) d hd
  obtain ⟨_,⟨l,hl,rfl⟩,he'⟩ := Metric.mem_closure_iff.mp h ε he
  exact ⟨l,hl,he'⟩

/-- Main theorem. The action, effects and state space all use the same chart. -/
theorem geometry :
    ∃ Q : BallChart K,
      (∀ n : K.Coords, ‖n‖ = 1 →
        ∃ R : Reader D, P.access.available R ∧ P.access.binary R.effect ∧
          R.pointer (Q.state n) = R.r ∧ R.pointer (Q.state (-n)) = R.s ∧
          ∀ z, R.effect (Q.state z) = (1 + ⟪n,z⟫)/2) ∧
      (2 ≤ finrank ℝ K.Dir → ∀ x y : K.Coords, ‖x‖ = 1 → ‖y‖ = 1 →
        ∃ g : P.motions.G, P.motions.op g (Q.state x) = Q.state y ∧
          P.motions.op g⁻¹ (Q.state y) = Q.state x) := by
  obtain ⟨Q⟩ := P.ball
  refine ⟨Q,Q.all_directions P.access,?_⟩
  intro hd x y hx hy
  obtain ⟨g,hg⟩ := P.transitive_small P.motions hd ((Q.sphere x).mpr hx) ((Q.sphere y).mpr hy)
  change P.motions.op g (Q.state x) = Q.state y at hg
  exact ⟨g,hg,by rw [← hg]; simpa using P.motions.inverse g⁻¹ (Q.state x)⟩

end Distinctions.Memory.Registration
