module

public import Distinctions.Intertwiner.Reduction
public import Distinctions.Dimension.Wire
public import Distinctions.Fresh.Partner

@[expose] public section

/-!
# Linear span of a physical generator's first-wire conjugates

Only the original curve is required to be physically available.
All other changes of basis merely preserve the two bodies. In
particular the fresh-partner circuit is used exactly once, before
passing to conjugates and taking their span.
-/

noncomputable section
namespace Distinctions.Memory.Derivation
open Dimension Branch Set Module
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H}

def orbitSpan (D : Pair K H) (B : Op J) : Submodule ℝ (Op J) :=
  Submodule.span ℝ (range fun g : Wire D => twist g B)

variable {B : Op J}
omit [FiniteDimensional ℝ V] in
theorem self_mem (D : Pair K H) (B : Op J) : B ∈ orbitSpan D B :=
  Submodule.subset_span ⟨Wire.id D,twist_id D B⟩

omit [FiniteDimensional ℝ V] in
theorem orbit_stable (g : Wire D) {A : Op J} (ha : A ∈ orbitSpan D B) :
    twist g A ∈ orbitSpan D B := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨h,rfl⟩ := ha
    exact Submodule.subset_span ⟨g.mul h,twist_mul g h B⟩
  | zero =>
    have h : twist g (0 : Op J) = 0 := by ext; simp [twist_apply]
    rw [h]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [twist_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [twist_smul]; exact Submodule.smul_mem _ _ ha

omit [FiniteDimensional ℝ V] in
theorem orbit_generator (hb : Generator H B) (a : orbitSpan D B) : Generator H a.val := by
  refine Generator.space H _ ?_ a.property
  rintro _ ⟨g,rfl⟩
  exact twist_generator g hb

variable (P : Registration D) (Q : BallChart K)
theorem orbit_tangents (F : ℝ → P.controls.Carrier) (h₀ : F 0 = 1)
    (hd : HasDerivAt (fun t => (P.controls.point (F t)).1) B 0)
    (a : orbitSpan D B) (y : K.Coords) :
    alpha D Q a.val y ∈ Submodule.span ℝ (tangents (rot Q (D:=D))) := by
  obtain ⟨A,hA⟩ := a
  change alpha D Q A y ∈ _
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨g,rfl⟩ := hA
    exact alpha_span_twist P Q g B y
      (generated_of_front Q B (fun _ hb => fresh_tangent P Q F h₀ hd hb) y)
  | zero => rw [map_zero,LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add,LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul,LinearMap.smul_apply]; exact Submodule.smul_mem _ _ ha

/-- The three empirical inputs to the reduction are made explicit so the
geometric proof and the marginal proof can be checked independently. -/
theorem three_of_orbit (hw : P.FirstWire) (dim : 2 ≤ finrank ℝ K.Dir)
    (F : ℝ → P.controls.Carrier) (h₀ : F 0 = 1)
    (hd : HasDerivAt (fun t => (P.controls.point (F t)).1) B 0)
    (hn : alpha D Q B ≠ 0)
    (hs : ∀ A : Op J, Generator H A → ∀ y, Skew (alpha D Q A y))
    (hr : ∀ A : Op J, Generator H A → beta D Q A = 0 → alpha D Q A = 0) :
    finrank ℝ K.Dir = 3 := by
  have hb : Generator H B := by
    refine ⟨_,?_,hd,fun t z hz => (F t).val.fwd hz⟩
    rw [h₀]; rfl
  let M := orbitSpan D B
  let L := (alpha D Q).domRestrict M
  let R := (beta D Q).domRestrict M
  have h : MarginalData (rot Q (D:=D)) L R := by
    refine ⟨wire_transitive P Q hw dim,?_,fun a => hs _ (orbit_generator hb a),
      fun a => hr _ (orbit_generator hb a),?_,orbit_tangents P Q F h₀ hd⟩
    · intro hL
      exact hn (LinearMap.congr_fun hL ⟨B,self_mem D B⟩)
    intro g a
    refine ⟨⟨twist g a.val,orbit_stable g a.property⟩,?_,?_⟩
    · exact fun x y => alpha_twist P Q g a.val x y
    · exact fun x => LinearMap.ext (beta_twist P Q g a.val x)
  simpa only [Body.Coords,finrank_euclideanSpace_fin] using h.three

end Distinctions.Memory.Derivation
