module

public import Distinctions.Work.Modes

@[expose] public section

/-!
# A finite spectral version of the comparison norm

The measured charge is a real symmetric bilinear form in histories,
with values in the dual of the shift space. Its *diagonal* is calibrated
by one returning meter per history. We use positivity on each resolved
band, explicit in the assumptions. The observer set can be any family
of tested shifts. A frequency seen with both signs is invisible.
-/

noncomputable section
namespace Distinctions.Work
variable {X ι E : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Module ℝ E]
  [Fintype ι]

abbrev Charge (X E : Type*) [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Module ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] X →ₗ[ℝ] ℝ

structure Account (p : ι → X →ₗ[ℝ] ℝ) (Q : ι → Charge X E) (U : Set X) : Prop where
  separated : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ -p j
  symmetric : ∀ i x y, Q i x y = Q i y x
  positive : ∀ i x u, u ∈ U → 0 ≤ Q i x x u
  measure : ∀ x, ∃ c : X → X → ℝ, Returns c ∧
    Reads c (fun a v => ∑ i, Real.cos (p i a) * Q i x x v)

namespace Account
variable {p : ι → X →ₗ[ℝ] ℝ} {Q : ι → Charge X E} {U : Set X} (h : Account p Q U)
  {i : ι} {u w : X}

include h in
theorem diagonal (hi : p i ≠ 0) (x : E) (u v : X) :
    p i u * Q i x x v = p i v * Q i x x u := by
  obtain ⟨c,hc,hr⟩ := h.measure x
  exact longitudinal p (fun j => Q j x x) h.separated hc hr i hi u v

private theorem polar (A : Charge X E) (hs : ∀ x y, A x y = A y x) (x y : E) (v : X) :
    A (x+y) (x+y) v = A x x v + 2*A x y v + A y y v := by
  simp only [map_add,LinearMap.add_apply,hs y x]
  ring

include h in
theorem aligned (hi : p i ≠ 0) (x y : E) (u v : X) :
    p i u * Q i x y v = p i v * Q i x y u := by
  have hz := h.diagonal hi (x+y) u v
  rw [polar _ (h.symmetric i) x y v,polar _ (h.symmetric i) x y u] at hz
  linarith [h.diagonal hi x u v, h.diagonal hi y u v]

include h in
/-- A frequency with opposite signs in two tested frames contributes
nothing, even in a mixed comparison. -/
theorem invisible (hu : u ∈ U) (hw : w ∈ U) (ha : 0 < p i u) (hb : p i w < 0) :
    Q i = 0 := by
  have hi : p i ≠ 0 := by intro he; simp [he] at ha
  have hz (x : E) (v : X) : Q i x x v = 0 := by
    have h₀ : Q i x x u = 0 := by
      apply le_antisymm _ (h.positive i x u hu)
      by_contra! hn
      have he := h.diagonal hi x u w
      exact (not_lt.mpr (mul_nonneg ha.le (h.positive i x w hw)))
        (he.trans_lt (mul_neg_of_neg_of_pos hb hn))
    exact (mul_eq_zero.mp (show p i u * Q i x x v = 0 by rw [h.diagonal hi x u v,h₀,mul_zero])).resolve_left ha.ne'
  ext x y v
  change Q i x y v = 0
  have ha' := polar (Q i) (h.symmetric i) x y v
  rw [hz,hz,hz] at ha'
  linarith

include h in
/-- Existence, positivity, frame agreement, and uniqueness of the scalar
comparison form. No restriction to timelike frequencies is required. -/
theorem gram (hu : u ∈ U) (hp : 0 < p i u) :
    ∃! B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ,
      (∀ x y, B x y = B y x) ∧ (∀ x, 0 ≤ B x x) ∧
      (∀ x y v, Q i x y v = p i v * B x y) ∧
      ∀ v : X, p i v ≠ 0 → ∀ x y, B x y = Q i x y v / p i v := by
  have hi : p i ≠ 0 := by intro he; simp [he] at hp
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun x =>
        { toFun := fun y => Q i x y u / p i u
          map_add' := fun y z => by simp [add_div]
          map_smul' := fun r y => by simp [mul_div_assoc] }
      map_add' := fun x y => by ext z; simp [add_div]
      map_smul' := fun r y => by ext z; simp [mul_div_assoc] }
  have he (x y : E) (v : X) : Q i x y v = p i v * B x y := by
    change Q i x y v = p i v * (Q i x y u / p i u)
    rw [← mul_div_assoc,eq_div_iff hp.ne',mul_comm]
    exact h.aligned hi x y u v
  refine ⟨B,⟨fun x y => ?_, fun x => div_nonneg (h.positive i x u hu) hp.le,
    he,fun v hv x y => ?_⟩,?_⟩
  · change Q i x y u / p i u = Q i y x u / p i u
    rw [h.symmetric i x y]
  · rw [he, mul_div_cancel_left₀ _ hv]
  · intro D hD
    ext x y
    exact hD.2.2.2 u hp.ne' x y

end Account
end Distinctions.Work
