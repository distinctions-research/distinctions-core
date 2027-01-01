module

public import Distinctions.Work.Meter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A translated one-mode gradient has longitudinal charge

Only derivatives on affine lines are required. Given a transverse
displacement v in the kernel of the frequency p, the return potential's
increment along v is constant as a function of the base point. The same
increment is the product of the mode profile and the transverse charge.
Nonconstant modulation therefore forces that charge to vanish.
-/

noncomputable section
namespace Distinctions.Work
variable {X : Type*} [AddCommGroup X] [Module ℝ X]

def Exact (F : X → X → ℝ) : Prop :=
  ∃ H : X → ℝ, ∀ a v : X, ∀ t : ℝ,
    HasDerivAt (fun s : ℝ => H (a + s • v)) (F (a + t • v) v) t

/-- This is a contact calibration at the second argument's diagonal
only. It does not prescribe a charge for any finite step. -/
def Reads (c F : X → X → ℝ) : Prop :=
  ∀ a v : X, HasDerivAt (fun s : ℝ => c a (a + s • v)) (F a v) 0

theorem Returns.calibrated {c F : X → X → ℝ} (h : Returns c) (hd : Reads c F) (a v : X)
    (t : ℝ) : HasDerivAt (fun s : ℝ => c 0 (a + s • v)) (F (a + t • v) v) t := by
  have hg := hd (a + t • v) v
  have h₀ := (hasDerivAt_id' t).sub_const t
  rw [← sub_self t] at hg
  have hg' := hg.comp (h:=fun s : ℝ => s-t) t (show HasDerivAt (fun s : ℝ => s-t) 1 t from h₀)
  have he (s : ℝ) :
      c (a + t • v) (a + t • v + (s-t) • v) + c 0 (a + t • v) = c 0 (a + s • v) := by
    rw [(closed_iff c 0).mp h, sub_add_cancel, add_assoc, ← add_smul, add_sub_cancel]
  simpa only [Function.comp_def,mul_one,he] using hg'.add_const (c 0 (a + t • v))

theorem Returns.exact_of_reads {c F : X → X → ℝ} (h : Returns c) (hd : Reads c F) :
    Exact F := ⟨c 0,h.calibrated hd⟩

private theorem same_slope {f g : ℝ → ℝ} {d : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (d t) t) (hg : ∀ t, HasDerivAt g (d t) t) :
    f 1 - g 1 = f 0 - g 0 := by
  have h (t : ℝ) : HasDerivAt (fun s => f s - g s) 0 t := by
    simpa only [sub_self] using (hf t).sub (hg t)
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) 1 0

/-- Return and diagonal calibration determine every finite-step charge. -/
theorem Returns.unique {c d F : X → X → ℝ} (hc : Returns c) (hd : Returns d)
    (h₁ : Reads c F) (h₂ : Reads d F) : c = d := by
  funext x y
  have he := same_slope (hc.calibrated h₁ x (y-x)) (hd.calibrated h₂ x (y-x))
  simp only [one_smul,add_sub_cancel,zero_smul,add_zero] at he
  rw [(closed_iff c 0).mp hc, (closed_iff d 0).mp hd]
  linarith

theorem Exact.transverse {p : X →ₗ[ℝ] ℝ} {q : X → ℝ} {f : ℝ → ℝ}
    (h : Exact (fun a v => f (p a) * q v)) (hn : ∃ a : X, f (p a) ≠ f 0)
    {v : X} (hv : p v = 0) : q v = 0 := by
  obtain ⟨H,hd⟩ := h
  obtain ⟨a,ha⟩ := hn
  have hs (b : X) : H (b + v) - H b = f (p b) * q v := by
    have hf (t : ℝ) : HasDerivAt (fun s : ℝ => H (b + s • v)) (f (p b) * q v) t := by
      simpa [hv] using hd b v t
    have he := same_slope (d:=fun _ => f (p b) * q v) hf
      (g:=fun s => (f (p b) * q v) * s)
      (fun t => by simpa using (hasDerivAt_id' t).const_mul (f (p b) * q v))
    simp at he
    linarith
  have hg (t : ℝ) : HasDerivAt (fun s : ℝ => H (v + s • a))
      (f (p (0 + t • a)) * q a) t := by simpa [hv] using hd v a t
  have hh := same_slope hg (hd 0 a)
  simp only [zero_smul,one_smul,add_zero,zero_add,add_comm v a] at hh
  have h₀ := hs 0
  simp at h₀
  apply (mul_eq_zero.mp (show (f (p a) - f 0) * q v = 0 by
    rw [sub_mul]
    linarith [hs a])).resolve_left (sub_ne_zero.mpr ha)

theorem Exact.longitudinal {p q : X →ₗ[ℝ] ℝ} {f : ℝ → ℝ}
    (h : Exact (fun a v => f (p a) * q v)) (hn : ∃ a : X, f (p a) ≠ f 0)
    (u v : X) : p u * q v = p v * q u := by
  have hz : p ((p u) • v - (p v) • u) = 0 := by simp [mul_comm]
  have hh := h.transverse hn hz
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  exact sub_eq_zero.mp hh

end Distinctions.Work
