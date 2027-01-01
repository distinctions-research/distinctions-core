module

public import Distinctions.Marginals.Decoupled
public import Distinctions.Dimension.TraceMotion

@[expose] public section

/-!
# A purity-changing flow has nonzero first marginal dependence

The group law transports the derivative at zero to every time. If
the first velocity depended only on its own input, the marginal
radius would never decrease. A single purity loss contradicts that.
-/
noncomputable section
namespace Distinctions.Memory.Derivation
open Branch Dimension Module Filter Topology
open scoped RealInnerProductSpace
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {B : Op J}

variable {D : Pair K H} (P : Registration D) (Q : BallChart K)

include P in
theorem pure_radius {a : V} (ha : K.Pure a) : ‖Q.coords a‖ = 1 := by
  apply (coord_sphere Q ha.1).mpr
  intro hm
  obtain ⟨x,hx,y,hy,e,_,h₁,h₀⟩ := P.two
  have eq (v : V) (hv : v ∈ K.K) : v = a :=
    hm.constant LinearMap.id (fun _ h => h) ha hv
  rw [eq x hx] at h₁
  rw [eq y hy] at h₀
  exact one_ne_zero (h₁.symm.trans h₀)

omit [FiniteDimensional ℝ V] in
theorem point_deriv (F : ℝ → P.controls.Carrier)
    (hadd : ∀ s t, F (s+t) = F s * F t)
    (hf : HasDerivAt (fun t => (P.controls.point (F t)).1) B 0)
    (z : J) (t : ℝ) :
    HasDerivAt (fun s => (F s).val.U z) (B ((F t).val.U z)) t := by
  let f (s : ℝ) := (P.controls.point (F s)).1
  have h₀ : HasDerivAt f B (t-t) := by simpa
  have h := h₀.scomp (h:=fun s => s - t) t ((hasDerivAt_id' t).sub_const t)
  rw [one_smul] at h
  have ht := h.clm_apply (hasDerivAt_const t ((F t).val.U z))
  simp only [map_zero,add_zero] at ht
  apply ht.congr_of_eventuallyEq
  filter_upwards with s
  change (F s).val.U z = (F (s-t) * F t).val.U z
  rw [← hadd,sub_add_cancel]

theorem alpha_nonzero (hb : Generator H B) (F : ℝ → P.controls.Carrier)
    (h₀ : F 0 = 1) (hadd : ∀ s t, F (s+t) = F s * F t)
    (hf : HasDerivAt (fun t => (P.controls.point (F t)).1) B 0)
    {a b : V} (ha : K.Pure a) (hk : K.Pure b)
    (himp : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬ K.Pure (D.left ((F t).val.U (D.prod a b)))) :
    alpha D Q B ≠ 0 := by
  intro he
  obtain ⟨t,ht⟩ := himp.exists
  have hz := (F t).val.fwd (D.valid ha.1 hk.1)
  apply ht
  apply P.access.boundary_pure P.compact (D.left_mem hz)
  apply (coord_sphere Q (D.left_mem hz)).mp
  have hn := radius_fixed (spatial Q D.left) (front_skew D Q hb Q.full.1).2
    (decoupled_left P Q hb he) _ (point_deriv P F hadd hf (D.prod a b)) t
  rw [h₀] at hn
  change ‖Q.coords (D.left ((F t).val.U (D.prod a b)))‖ = ‖Q.coords (D.left (D.prod a b))‖ at hn
  rw [hn,D.fst ha.1 hk.1,pure_radius P Q ha]

end Distinctions.Memory.Derivation
