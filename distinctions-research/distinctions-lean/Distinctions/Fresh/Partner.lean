module

public import Distinctions.Fresh.Completion
public import Distinctions.Intertwiner.Setup

@[expose] public section

/-!
# First-wire tangents from a fresh partner

For a two-sided path of permitted pair gates use a fixed partner on a
fresh port. The local channel and its first-wire implementation each
have a reversible limit. Power-by-power compatibility makes the limits
a single wire symmetry. Only the initial path uses permitted gates.
-/
noncomputable section
namespace Distinctions.Memory.Derivation
open Branch Dimension Filter Topology
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H}

private theorem lifted_power {L : Op V} {M : Op J}
    (h : ∀ x y, M (D.prod x y) = D.prod (L x) y) (n : ℕ) (x y : V) :
    (M ^ n) (D.prod x y) = D.prod ((L ^ n) x) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,ih,h]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]

theorem lift_tangent (P : Registration D) (L : ℝ → V →ₗ[ℝ] V) (M : ℝ → J →ₗ[ℝ] J)
    (h₀ : L 0 = LinearMap.id) (hs : ∀ t x, x ∈ K.K → L t x ∈ K.K)
    (hd : ∀ x, DifferentiableAt ℝ (fun t => L t x) 0)
    (hm : ∀ t z, z ∈ H.K → M t z ∈ H.K)
    (hp : ∀ t x y, M t (D.prod x y) = D.prod (L t x) y) :
    ∃ c : ℝ → Wire D, (c 0).single = Gate.identity K ∧
      ∀ x w, HasDerivAt (fun t => L t x) w 0 → HasDerivAt (fun t => (c t).single.U x) w 0 := by
  have hm₀ : M 0 = LinearMap.id := by
    apply LinearMap.ext_on P.wiring.spans
    rintro _ ⟨x,y,rfl⟩
    rw [hp,h₀]
    rfl
  have hmd (z : J) : DifferentiableAt ℝ (fun t => M t z) 0 := by
    have hz : z ∈ Submodule.span ℝ {q | ∃ x y : V, q = D.prod x y} := by
      rw [P.wiring.spans]; trivial
    induction hz using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x,y,rfl⟩ := hu
      simp only [hp]
      exact (map_deriv (D.prod.flip y) (hd x).hasDerivAt).differentiableAt
    | zero => simp
    | add _ _ _ _ hx hy => simpa only [map_add] using hx.add hy
    | smul r _ _ hx => simpa only [map_smul] using hx.const_smul r
  obtain ⟨c,hc,hl,he⟩ := complete_channel P.compact L h₀ hs hd
  obtain ⟨g,_,hg,_⟩ := complete_channel P.pairCompact M hm₀ hm hmd
  have hh (t : ℝ) (x y : V) : (g t).U (D.prod x y) = D.prod ((c t).U x) y := by
    have hh' := ((D.prod.flip y).continuous_of_finiteDimensional.continuousAt.tendsto.comp
      (hl t x))
    apply tendsto_nhds_unique (hg t _)
    exact hh'.congr' (Eventually.of_forall fun n =>
      (lifted_power (D:=D) (L:=LinearMap.toContinuousLinearMap (L (t/n)))
        (M:=LinearMap.toContinuousLinearMap (M (t/n))) (hp _) n x y).symm)
  exact ⟨fun t => ⟨c t,g t,hh t⟩,hc,he⟩

theorem coords_rot_axis (Q : BallChart K) (A : Gate K) (x : K.Coords) :
    Q.coords (A.U (axis Q x)) = Q.rotation A x := by
  apply Q.axis.injective
  apply Subtype.ext
  rw [Q.coords_apply]
  have hu : K.u (A.U (axis Q x)) = 0 :=
    LinearMap.mem_ker.mp (A.onDir (Q.axis x)).property
  rw [hu,zero_smul,sub_zero]
  change A.U (axis Q x) = (Q.axis (Q.axis.symm (A.onDir (Q.axis x))) : V)
  rw [Q.axis.apply_symm_apply]
  rfl

theorem fresh_tangent (P : Registration D) (Q : BallChart K) (F : ℝ → P.controls.Carrier)
    (h₀ : F 0 = 1) {B : Op J} (hd : HasDerivAt (fun t => (P.controls.point (F t)).1) B 0)
    {b : V} (hb : b ∈ K.K) : front D Q B b ∈ tangents (rot Q (D:=D)) := by
  let L (t : ℝ) := D.left ∘ₗ (F t).val.U.toLinearMap ∘ₗ D.prod.flip b
  let M (t : ℝ) := P.wiring.use (Gate.identity H) (F t).val b
  have hL : L 0 = LinearMap.id := by
    unfold L
    rw [h₀]
    exact LinearMap.ext (Reader.left_all (D:=D) hb)
  have hv (t : ℝ) (x : V) (hx : x ∈ K.K) : L t x ∈ K.K :=
    D.left_mem ((F t).val.fwd (D.valid hx hb))
  have hder (x : V) : HasDerivAt (fun t => L t x) (D.left (B (D.prod x b))) 0 := by
    have h' := hd.clm_apply (hasDerivAt_const (0:ℝ) (D.prod x b))
    simp only [map_zero,add_zero] at h'
    exact map_deriv D.left h'
  have hm (t : ℝ) := P.wiring.legal _ _ b P.controls.unit (F t).property hb
  have hp (t : ℝ) (x y : V) : M t (D.prod x y) = D.prod (L t x) y :=
    P.wiring.product _ _ _ _ _
  obtain ⟨c,hc,hc'⟩ := lift_tangent P L M hL hv (fun x => (hder x).differentiableAt) hm hp
  let A (t : ℝ) := (Q.rotation (c t).single).toLinearEquiv.toLinearMap
  have ha (t : ℝ) (x : K.Coords) : A t x = Q.coords ((c t).single.U (axis Q x)) :=
    (coords_rot_axis Q _ _).symm
  have hh (x : K.Coords) : HasDerivAt (fun t => A t x) (front D Q B b x) 0 := by
    simp only [ha]
    exact Q.coords.hasFDerivAt.comp_hasDerivAt 0 (hc' _ _ (hder (axis Q x)))
  let C (t : ℝ) := LinearMap.toContinuousLinearMap (A t)
  have hC : DifferentiableAt ℝ C 0 := Flow.operator_diff A (fun x => (hh x).differentiableAt)
  refine ⟨C,deriv C 0,?_,?_,hC.hasDerivAt,fun t => ⟨c t,fun _ => rfl⟩⟩
  · apply LinearMap.ext
    intro x
    have h' := hC.hasDerivAt.clm_apply (hasDerivAt_const (0:ℝ) x)
    simp only [map_zero,add_zero] at h'
    exact h'.unique (hh x)
  apply ContinuousLinearMap.ext
  intro x
  change Q.rotation (c 0).single x = x
  rw [hc]
  exact Q.axis.symm_apply_apply x

end Distinctions.Memory.Derivation
