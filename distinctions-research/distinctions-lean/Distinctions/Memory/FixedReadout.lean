module

public import Distinctions.Memory.Geometry

@[expose] public section

/-!
# One fixed binary readout suffices

For a fixed readout the endpoint and the operation retaining the other
wire are forced. Complementary outcomes supply each other's residual.
This discharges the template and positivity fields of Registration.
-/
noncomputable section
namespace Distinctions.Memory
open Set
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H} {P : Gate H → Prop}

namespace Wiring

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ J] in
theorem product_ext (L : Wiring D P) {f g : J →ₗ[ℝ] V}
    (h : ∀ x ∈ K.K, ∀ y ∈ K.K, f (D.prod x y) = g (D.prod x y)) : f = g := by
  apply LinearMap.ext_on L.spans
  rintro _ ⟨x,y,rfl⟩
  suffices f.comp (D.prod.flip y) = g.comp (D.prod.flip y) from LinearMap.congr_fun this x
  apply LinearMap.ext_on K.spans
  intro s hs
  suffices f.comp (D.prod s) = g.comp (D.prod s) from LinearMap.congr_fun this y
  apply LinearMap.ext_on K.spans
  exact h s hs

end Wiring

namespace Reader
variable {R T : Reader D}

omit [FiniteDimensional ℝ J] in
theorem same_of_readout (A : Access D) (L : Wiring D P) (hc : IsCompact K.K)
    (hb : R.blank = T.blank) (he : R.test = T.test) : R.Same T := by
  refine ⟨hb,A.singleton_face hc (fun z hz => (R.probability z hz).2) R.no.1 R.miss
    R.yes.1 T.yes.1 R.hit (by rw [he,T.hit]),?_⟩
  apply L.product_ext
  intro x hx y hy
  rw [R.on_product x hx y hy,T.on_product x hx y hy,he]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ J] in
theorem complement (L : Wiring D P) (he : T.test = K.u - R.test) :
    D.left - R.retain = T.retain := by
  apply L.product_ext
  intro x hx y hy
  rw [LinearMap.sub_apply,D.fst hx hy,R.on_product x hx y hy,T.on_product x hx y hy,
    he,LinearMap.sub_apply,K.normed hy,sub_smul,one_smul]

end Reader

/-- Use the two orientations of a single readout. They may be attached
to arbitrarily many different permitted gates. -/
def Registration.ofFixed (hc : IsCompact K.K) (hj : IsCompact H.K)
    (A : Access D) (ht : A.Two) (C : ClosedControls H) (L : Wiring D C.allowed)
    (legal : ∀ R, A.available R → C.allowed R.gate)
    (T S : Reader D) (blank : S.blank = T.blank) (opposite : S.test = K.u - T.test)
    (fixed : ∀ R, A.available R → R.blank = T.blank ∧ (R.test = T.test ∨ R.test = S.test)) :
    Registration D where
  compact := hc
  pairCompact := hj
  access := A
  two := ht
  controls := C
  wiring := L
  permitted := legal
  residual R hR z hz := by
    rcases (fixed R hR).2 with h|h
    · rw [Reader.complement L (R:=R) (T:=S) (by rw [h,opposite])]
      exact S.positive z hz
    · rw [Reader.complement L (R:=R) (T:=T) (by rw [h,opposite,sub_sub_cancel])]
      exact T.positive z hz
  labels := {T,S}
  small := ((finite_singleton S).insert T).countable
  template R hR := by
    obtain ⟨hb,h|h⟩ := fixed R hR
    · exact ⟨T,by simp,Reader.same_of_readout A L hc hb h⟩
    · exact ⟨S,by simp,Reader.same_of_readout A L hc (hb.trans blank.symm) h⟩

end Distinctions.Memory
