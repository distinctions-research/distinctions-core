module

public import Distinctions.Memory.LocalGroup
public import Distinctions.Memory.Coverage

@[expose] public section

/-!
# Orbit coverage by the connected physical group

Two different compact orbits can be separated by an invariant analytic
scalar. The circuit for the reader velocity generates a path in the
identity component by the channel product formula. Every such scalar
is therefore stationary for the coverage theorem. The boundary cannot
meet two orbits.
-/
noncomputable section
namespace Distinctions.Memory
open Set Branch Module

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : Set (Op V)} {K : Body V}

namespace LocalGroup
variable (M : LocalGroup S)

def back (g : M.G) := (M.op g⁻¹).toLinearMap

theorem back_mul (g k : M.G) (x : V) : M.back g (M.back k x) = M.back (k*g) x := by
  unfold back
  rw [mul_inv_rev,M.act]
  rfl

theorem back_one (x : V) : M.back 1 x = x := by
  rw [back,inv_one,M.unit]; rfl

theorem back_cont (x : V) : Continuous (fun g => M.back g x) :=
  (M.continuous.comp continuous_inv).clm_apply continuous_const

theorem separate [FiniteDimensional ℝ V] (x y : V) (h : ¬∃ g, M.op g x = y) :
    ∃ f : V → ℝ, (∀ z, AnalyticAt ℝ f z) ∧ f x = 0 ∧ f y ≠ 0 ∧
      ∀ g z, f (M.op g z) = f z := by
  let p := fun g => M.back g x
  have h₁ (g : M.G) (z : V) (he : M.back g z = p 1) : z ∈ range p := by
    change M.back g z = M.back 1 x at he
    rw [M.back_one] at he
    refine ⟨g⁻¹, ?_⟩
    unfold p
    rw [← he,M.back_mul,mul_inv_cancel,M.back_one]
  have hy : y ∉ range p := by
    rintro ⟨g,hg⟩
    exact h ⟨g⁻¹,hg⟩
  obtain ⟨f,ha,hf,hz,hi⟩ := Orbit.separator p M.back M.back_cont
    (fun g k => M.back_mul g k x) h₁ hy
  refine ⟨f,ha,(congrArg f (M.back_one x).symm).trans (hz 1),hf,fun g z => ?_⟩
  have he := hi g⁻¹ z (fun k => M.back_mul k g⁻¹ z)
  simpa only [back,inv_inv,ContinuousLinearMap.coe_coe] using he

end LocalGroup

/-- The closed monoid of physically available local channels. -/
structure Channels (K : Body V) (S : Set (Op V)) : Prop where
  closed : IsClosed S
  unit : 1 ∈ S
  mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S
  valid : ∀ a ∈ S, ∀ x ∈ K.K, a x ∈ K.K

variable {J G : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ J] [Group G] [TopologicalSpace G]
  {H : Body J} {D : Pair K H} {A : Access D} {U : Controls G H}

def Executes (A : Access D) (U : Controls G H) (L : Wiring D (· ∈ range U.gate))
    (S : Set (Op V)) :=
  ∀ R, A.available R → ∀ C ∈ range U.gate, LinearMap.toContinuousLinearMap (R.circuit L C) ∈ S

namespace Registry
variable (W : Registry A U) (L : Wiring D (· ∈ range U.gate))
  (hs : Channels K S) (he : Executes A U L S) (M : LocalGroup S)

include hs he in
theorem invariant_stationary {f : V → ℝ} (ha : ∀ z, AnalyticAt ℝ f z)
    (hi : ∀ g z, f (M.op g z) = f z) : Stationary A U f := by
  intro R hR x hx hr _ C F B h₀ hp hf hb
  have hL : (fun t => R.circuit L (C t)) 0 = LinearMap.id := by
    simpa [h₀] using R.circuit_self L
  obtain ⟨c,hc,horb,_,hd⟩ := M.orbit_motion hs.closed hs.unit hs.mul
    (fun t => R.circuit L (C t)) x _ (fun t => he R hR _ (hp t)) hL
    (R.circuit_diff L hf hb) (R.circuit_deriv L hx hr h₀ hf hb)
  have hconst : f ∘ c = fun _ => f x := by
    funext t
    obtain ⟨g,hg⟩ := horb t
    exact (congrArg f hg).trans (hi g x)
  have h := (ha (c 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [hc,hconst] at h
  exact h.unique (hasDerivAt_const (0:ℝ) (f x))

variable [CompactSpace G] [IsTopologicalGroup G]

include W hs he in
theorem transitive (M : LocalGroup S) (hc : IsCompact K.K) {m : V} (hm : K.Full m)
    (hd : 2 ≤ finrank ℝ K.Dir) {x y : V}
    (hx : x ∈ K.K ∧ ¬K.Full x) (hy : y ∈ K.K ∧ ¬K.Full y) :
    ∃ g, M.op g x = y := by
  by_contra hn
  obtain ⟨f,ha,hx',hy',hi⟩ := M.separate x y hn
  exact hy' ((W.boundary_constant hc hm hd ha (invariant_stationary L hs he M ha hi)
    hx hy).symm.trans hx')

include W hs he in
theorem connected_action (hc : IsCompact K.K) {m : V} (hm : K.Full m)
    (hd : 2 ≤ finrank ℝ K.Dir) :
    ∃ M : LocalGroup S, ∀ x y, (x ∈ K.K ∧ ¬K.Full x) → (y ∈ K.K ∧ ¬K.Full y) →
      ∃ g, M.op g x = y := by
  let M := LocalGroup.ofClosed S K hc hs.closed hs.unit hs.mul hs.valid
  exact ⟨M, fun _ _ => W.transitive L hs he M hc hm hd⟩

end Registry
end Distinctions.Memory
