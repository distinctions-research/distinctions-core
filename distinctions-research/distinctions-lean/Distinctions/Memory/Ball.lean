module

public import Distinctions.Memory.Coverage
public import Distinctions.Memory.RoundEuclidean

@[expose] public section

/-!
# The registration theorem, ball part

The energy proof uses the actual local circuits only once. It needs
neither closure of the local channels under limits nor a transitive
group assumption. The distinct question of physical access to rotations
is handled separately.
-/
noncomputable section
namespace Distinctions.Memory

open Set Branch Module
variable {V J G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H}

def Access.Two (A : Access D) :=
  ∃ x ∈ K.K, ∃ y ∈ K.K, ∃ e, A.binary e ∧ e x = 1 ∧ e y = 0

theorem Access.Two.anchor [FiniteDimensional ℝ V] {A : Access D} (ht : A.Two) :
    (∃ m, K.Full m) ∧ 0 < finrank ℝ K.Dir := by
  obtain ⟨x,hx,y,hy,e,he,hx',hy'⟩ := ht
  refine ⟨⟨_,A.full_pair hx hy he hx' hy' (p:=1/2) (by norm_num) (by norm_num)⟩,?_⟩
  have h : x-y ∈ K.Dir := LinearMap.mem_ker.mpr (by rw [map_sub,K.normed hx,K.normed hy,sub_self])
  have hn : (⟨x-y,h⟩ : K.Dir) ≠ 0 := by
    intro hz
    have heq := sub_eq_zero.mp (show x-y = 0 from congrArg Subtype.val hz)
    exact one_ne_zero (hx'.symm.trans ((congrArg e heq).trans hy'))
  letI : Nontrivial K.Dir := ⟨⟨_,_,hn⟩⟩
  exact Module.finrank_pos

namespace Registry
variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  {A : Access D} {U : Controls G H} (W : Registry A U)
  (L : Wiring D (· ∈ range U.gate))

include L in
omit [CompactSpace G] [IsTopologicalGroup G] in
theorem energy_stationary (hc : IsCompact K.K) :
    Stationary A U (K.invariantForm hc).q := by
  intro R _ x hx hr _ C F B h₀ hp hf hb
  let Q := K.invariantForm hc
  let w := R.velocity x B F
  let v := fun t : ℝ => x + t • w
  have hv : HasDerivAt v w 0 := by simpa [v] using
    (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x)
  have he : v 0 = x := by simp [v]
  have h₁ := (Q.analytic (v 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hv
  have h₂ := Q.deriv_q hv
  have h := h₁.unique h₂
  rw [he,show Q.B x w = 0 from R.velocity_skew L hc hp hx hr h₀ hf hb,mul_zero] at h
  exact h

include W L in
theorem countable_energy (hc : IsCompact K.K) {m : V} (hm : K.Full m) :
    ((K.invariantForm hc).q '' {x | x ∈ K.K ∧ ¬K.Full x}).Countable :=
  W.boundary_countable hc hm (K.invariantForm hc).analytic (energy_stationary (A:=A) (U:=U) L hc)

include W L in
theorem ball (hc : IsCompact K.K) (ht : A.Two) : Nonempty (BallChart K) := by
  obtain ⟨⟨m,hm⟩,hd⟩ := ht.anchor
  exact (K.invariantForm hc).unit_ball hc hm hd (W.countable_energy L hc hm)

end Registry
end Distinctions.Memory
