module

public import Distinctions.Radiation.Pulse

@[expose] public section

/-!
# Independence of the screen basis

We use the bilinear extension of the spatial dot product. Vanishing shear
means the restriction of the quadratic form to the transverse plane is
a scalar multiple of that dot product. This includes the exceptional
momenta where the polynomial screen itself vanishes.
-/
noncomputable section
namespace Distinctions.Radiation
open Flight

def length (w : Four) := w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2
def dot (u w : Four) := u 1*w 1 + u 2*w 2 + u 3*w 3
def Q (k : Space) := k 1 ^ 2 + k 2 ^ 2
def transverse (k : Space) (w : Four) :=
  w 0 = 0 ∧ (k 0:ℂ)*w 1 + (k 1:ℂ)*w 2 + (k 2:ℂ)*w 3 = 0

def quad (J : Tensor) (w : Four) := pair w w J

theorem same_shell (p : ℝ) (P : Tensor) (h : P = xy p ∨ P = turn (diag p) ∨ P = xz p)
    (l : Fin 4) : P 0 l = 1 ∧ length (fun i => P i l) = (p:ℂ)^2 := by
  have hd : 2*(diag p:ℂ)^2 = (p:ℂ)^2 := by exact_mod_cast diag_sq p
  rcases h with rfl|rfl|rfl <;> fin_cases l <;>
    simp [length,xy,turn,xz] <;> linear_combination hd

theorem split_vector (k : Space) (w : Four) (h : transverse k w) :
    ((lenSq k:ℂ)*Q k) • w =
    ((lenSq k:ℂ)*dot (first k) w) • first k + dot (second k) w • second k := by
  funext i
  fin_cases i <;> simp [dot,first,second,lenSq,Q,h.1]
  · linear_combination (k 0:ℂ)*((k 1:ℂ)^2+(k 2:ℂ)^2)*h.2
  · linear_combination (k 1:ℂ)*((k 1:ℂ)^2+(k 2:ℂ)^2)*h.2
  · linear_combination (k 2:ℂ)*((k 1:ℂ)^2+(k 2:ℂ)^2)*h.2

theorem split_length (k : Space) (w : Four) (h : transverse k w) :
    (lenSq k:ℂ)*dot (first k) w ^ 2 + dot (second k) w ^ 2 =
      (lenSq k:ℂ)*Q k*length w := by
  have he := congrArg (fun x => dot x w) (split_vector k w h)
  simp only [dot,Pi.smul_apply,Pi.add_apply,smul_eq_mul] at he
  unfold length dot
  linear_combination -he

theorem quad_scale (J : Tensor) (w : Four) (c : ℂ) :
    quad J (c • w) = c^2*quad J w := by
  simp only [quad,pair,LinearMap.sum_apply,LinearMap.smul_apply,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem quad_add (J : Tensor) (u v : Four) (a b : ℂ) :
    quad J (a • u + b • v) = a^2*quad J u + b^2*quad J v +
      a*b*(pair u v J + pair v u J) := by
  simp only [quad,pair,LinearMap.sum_apply,LinearMap.smul_apply,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem isotropic {k : Space} {J : Tensor} (hq : Q k ≠ 0)
    (ha : A k J = 0) (hb : B k J = 0) {w : Four} (hw : transverse k w) :
    quad J w = (quad J (first k) / Q k) * length w := by
  have hl : lenSq k ≠ 0 := by
    have hq' : 0 ≤ Q k := by unfold Q; positivity
    have h : 0 < Q k := hq'.lt_of_ne hq.symm
    unfold lenSq
    unfold Q at h
    nlinarith [sq_nonneg (k 0)]
  have h₁ : (lenSq k:ℂ)*quad J (first k) = quad J (second k) := sub_eq_zero.mp ha
  have h₂ : pair (first k) (second k) J + pair (second k) (first k) J = 0 := hb
  have he := congrArg (quad J) (split_vector k w hw)
  rw [quad_scale,quad_add,← h₁,h₂,mul_zero,add_zero] at he
  have hq' := Complex.ofReal_ne_zero.mpr hq
  have hl' := Complex.ofReal_ne_zero.mpr hl
  rw [div_mul_eq_mul_div,eq_div_iff hq']
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hl') hq')
  linear_combination he + (lenSq k:ℂ) * quad J (first k) * split_length k w hw

theorem collapsed {k : Space} (h : Q k = 0) (p b m : ℝ) : experiment p b m k = 0 := by
  unfold Q at h
  have hy : k 1 = 0 := by nlinarith [sq_nonneg (k 2)]
  have hz : k 2 = 0 := by nlinarith [sq_nonneg (k 1)]
  have hu : first k = 0 := by funext i; fin_cases i <;> simp [first,hy,hz]
  have hb : B k = 0 := by simp [B,pair,hu]
  simp [experiment,pulse,minor,hb]

/-- Even on the exceptional axis the entire transverse quadratic
form is isotropic. This does not require a continuous basis choice. -/
theorem all_screens (p b m : ℝ) (k : Space) :
    ∃ c : ℂ, ∀ w, transverse k w → quad (experiment p b m k) w = c * length w := by
  by_cases h : Q k = 0
  · refine ⟨0,fun w _ => ?_⟩
    simp [collapsed h,quad]
  obtain ⟨ha,hb,_⟩ := experiment_dark p b m k
  exact ⟨_,fun _ hw => isotropic h ha hb hw⟩

end Distinctions.Radiation
