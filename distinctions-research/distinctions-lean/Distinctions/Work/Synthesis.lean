module

public import Distinctions.Work.Modes

@[expose] public section

/-!
# Synthesis of a returning meter

Converse to frequency isolation, allowing a static mode. When the
obstruction vanishes, we construct a finite-step meter by integrating
each component and prove uniqueness from its infinitesimal readings.
-/

noncomputable section
namespace Distinctions.Work
variable {X ι : Type*} [AddCommGroup X] [Module ℝ X]

private theorem atom (p q : X →ₗ[ℝ] ℝ) (h : ∀ u v, p u * q v = p v * q u) :
    Exact (fun a v => Real.cos (p a) * q v) := by
  by_cases hz : p = 0
  · refine ⟨q, fun a v t => ?_⟩
    simpa [hz] using ((hasDerivAt_id' t).mul_const (q v)).const_add (q a)
  obtain ⟨u,hu⟩ : ∃ u, p u ≠ 0 := by
    by_contra! hn
    exact hz (LinearMap.ext hn)
  refine ⟨fun a => Real.sin (p a) * (q u / p u),fun a v t => ?_⟩
  have he : p v * (q u / p u) = q v := by
    rw [← mul_div_assoc,div_eq_iff hu,← h,mul_comm]
  simpa [mul_assoc,he] using
    (((hasDerivAt_id' t).mul_const (p v)).const_add (p a)).sin.mul_const (q u / p u)

theorem synthesize {F : X → X → ℝ} (h : Exact F) :
    ∃! c, Returns c ∧ Reads c F := by
  obtain ⟨H,hd⟩ := h
  let c : X → X → ℝ := fun x y => H y - H x
  have hc : Returns c := by
    apply (closed_iff c 0).mpr
    intro x y
    dsimp [c]
    ring
  have hh : Reads c F := by
    intro a v
    simpa [c] using (hd a v 0).sub_const (H a)
  exact ⟨c,⟨hc,hh⟩,fun d h => h.1.unique hc h.2 hh⟩

theorem meter_iff [Fintype ι] (p q : ι → X →ₗ[ℝ] ℝ)
    (sep : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ -p j) :
    (∃! c, Returns c ∧ Reads c (fun a v => ∑ i, Real.cos (p i a) * q i v)) ↔
      ∀ i u v, p i u * q i v = p i v * q i u := by
  constructor
  · rintro ⟨c,⟨hc,hd⟩,_⟩ i u v
    by_cases hz : p i = 0
    · simp [hz]
    exact longitudinal p q sep hc hd i hz u v
  · intro h
    choose H hd using fun i => atom (p i) (q i) (h i)
    refine synthesize ⟨fun x => ∑ i, H i x, fun a v t => ?_⟩
    exact HasDerivAt.sum (A := fun i s => H i (a+s • v)) fun i _ => hd i a v t

end Distinctions.Work
