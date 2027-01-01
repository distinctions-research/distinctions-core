module

public import Distinctions.Intertwiner.Setup

@[expose] public section

/-!
# Two-sided velocities form a linear space

The physical curves need only be differentiable at zero. The exponential
of each velocity preserves the full body, by the finite channel product
formula and closedness.
-/

noncomputable section
namespace Distinctions.Memory.Derivation.Generator
open NormedSpace Branch
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
  {H : Body J} {A B : Op J}

theorem zero (H : Body J) : Generator H 0 :=
  ⟨fun _ => 1,rfl,hasDerivAt_const _ _,fun _ _ h => h⟩

theorem add (ha : Generator H A) (hb : Generator H B) : Generator H (A+B) := by
  obtain ⟨a,ha,da,pa⟩ := ha
  obtain ⟨b,hb,db,pb⟩ := hb
  refine ⟨fun t => a t * b t,by simp [ha,hb],?_,fun t x hx => pa _ _ (pb t x hx)⟩
  simpa only [ha,hb,one_mul,mul_one] using da.mul db

theorem smul (s : ℝ) (ha : Generator H A) : Generator H (s • A) := by
  obtain ⟨a,h,d,p⟩ := ha
  have hd : HasDerivAt (fun t : ℝ => s*t) s 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul s
  have da : HasDerivAt a A (s*0) := by simpa
  exact ⟨fun t => a (s*t),by simpa,da.scomp _ hd,fun t => p (s*t)⟩

theorem space (H : Body J) (s : Set (Op J)) (h : ∀ A ∈ s, Generator H A)
    {B : Op J} (hb : B ∈ Submodule.span ℝ s) : Generator H B := by
  induction hb using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => exact zero H
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul r _ _ hx => exact hx.smul r

variable [FiniteDimensional ℝ J]

theorem exp_mem (hb : Generator H B) (hc : IsCompact H.K) (t : ℝ)
    (z : J) (hz : z ∈ H.K) : exp ℝ (t • B) z ∈ H.K := by
  letI := FiniteDimensional.complete ℝ J
  obtain ⟨c,h₀,hd,hp⟩ := hb
  let S := {a : Op J | ∀ x ∈ H.K, a x ∈ H.K}
  have hs : IsClosed S := by
    have he : S = ⋂ x ∈ H.K, {a : Op J | a x ∈ H.K} := by ext; simp [S]
    rw [he]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      hc.isClosed.preimage (continuous_id.clm_apply continuous_const)
  have hm := Flow.exp_mem S hs (fun _ h => h)
    (fun _ ha _ hb' x hx => ha _ (hb' x hx)) h₀ hp hd t
  exact hm z hz

end Distinctions.Memory.Derivation.Generator
