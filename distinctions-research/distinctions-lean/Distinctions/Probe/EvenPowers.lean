module

public import Distinctions.Probe.Spectrum

@[expose] public section

/-!
# Exact coordinates for even insertions

We do not need to choose phases or invoke a norm-equivalence constant.
There are two coefficients, independent of context, multiplying the fixed
two-step differences at 0 and 1. Their positive quadratic form equals the
symmetrized rate divided by the rate at two steps.
-/

noncomputable section
namespace Distinctions.Probe.Modes

def Rec (t : ℝ) (f : Seq) := ∀ j, delta f (j+2) = t * delta f (j+1) - delta f j

def Coord (t : ℝ) (j : ℤ) (u v : ℝ) : Prop :=
  u^2 + t*u*v + v^2 = u+t*v ∧
  ∀ f, Rec t f → ∀ k : ℤ, f (k+2*j) - f k = u*delta f k + v*delta f (k+1)

variable {t u v : ℝ} {j : ℤ}

private theorem Coord.next (h : Coord t j u v) :
    Coord t (j+1) (1-u-t*v) (t*u+(t^2-1)*v) := by
  constructor
  · linear_combination h.1
  intro f hf k
  have he := h.2 f hf (k+2)
  rw [show k+2+2*j=k+2*(j+1) by ring,show k+2+1=k+1+2 by omega,hf (k+1),
    show k+1+1=k+2 by omega,hf k] at he
  unfold delta at *
  linarith only [he]

private theorem Coord.prev (h : Coord t j u v) :
    Coord t (j-1) ((t^2-1)*(u-1)+t*v) (-t*(u-1)-v) := by
  constructor
  · linear_combination h.1
  intro f hf k
  have he := h.2 f hf (k-2)
  have h₁ := hf (k-2)
  have h₂ := hf (k-1)
  rw [show k-2+2*j=k+2*(j-1) by ring,show k-2+1=k-1 by omega] at he
  rw [show k-2+2=k by omega,show k-2+1=k-1 by omega] at h₁
  rw [show k-1+2=k+1 by omega,show k-1+1=k by omega] at h₂
  have h₀ : f k - f (k-2) = delta f (k-2) := by unfold delta; rw [sub_add_cancel]
  linear_combination he - h₀ + (u-1)*h₁ + (t*(u-1)+v)*h₂

theorem coordinates (t : ℝ) (j : ℤ) : ∃ u v, Coord t j u v := by
  induction j using Int.induction_on with
  | hz => exact ⟨0,0,by simp [Coord]⟩
  | hp n ih => obtain ⟨u,v,h⟩ := ih; exact ⟨_,_,h.next⟩
  | hn n ih => obtain ⟨u,v,h⟩ := ih; exact ⟨_,_,h.prev⟩

variable {f : Seq}
theorem Rec.rev (h : Rec t f) : Rec t (fun i => f (-i)) := by
  intro k
  have hh := h (-k-4)
  unfold delta at *
  simp only [show -k-4+2=-k-2 by omega,show -k-4+1=-k-3 by omega,
    show -k-2+2=-k by omega,show -k-3+2=-k-1 by omega,neg_add_rev] at *
  ring_nf at *
  linarith only [hh]

def symmetric (f : Seq) (j : ℤ) := (f (2*j)+f (-(2*j)))/2 - f 0

theorem Coord.symmetric_eq (h : Coord t j u v) (hf : Rec t f) :
    symmetric f j = (u^2+t*u*v+v^2)*symmetric f 1 := by
  have hp := h.2 f hf 0
  have hn := h.2 _ hf.rev 0
  have h₁ := hf (-3)
  have h₂ := hf (-1)
  unfold delta at hp hn h₁ h₂
  rw [h.1]
  unfold symmetric
  norm_num at hp hn h₁ h₂ ⊢
  linear_combination hp/2 + hn/2 + (v/2)*h₂ - (v/2)*h₁

theorem size (ht : t^2 < 4) :
    (4-t^2) * (|u|+|v|)^2 ≤ 16 * (u^2+t*u*v+v^2) := by
  have h1 : (|u|+|v|)^2 ≤ 2*(u^2+v^2) := by
    linarith only [sq_nonneg (|u|-|v|),sq_abs u,sq_abs v]
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.le)
  linarith only [h2,sq_nonneg (2*u+t*v),sq_nonneg (2*v+t*u)]

end Distinctions.Probe.Modes
