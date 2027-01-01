module

public import Distinctions.Comparison.Fairness

@[expose] public section

/-!
# The two-branch experiment forces the entire fair restart law

After fairness is established, translate the response by the inverse of
the first move. Its restart equation holds before calibration. The
boundedness of two adjacent steps forces calibration as well, allowing
the positive-kernel theorem to identify the shifted and original profiles.
-/

namespace Distinctions.Comparison

variable {G : Type*} [Group G] {f : G → ℝ} {a b m : G} {p : ℝ}

/-- The two axis calibrations and the minor through the blank suffice. -/
structure Calibrated (f : G → ℝ) (a b : G) (p : ℝ) : Prop where
  left : ∀ x, mix f a b p x 1 = f x
  right : ∀ y, mix f a b p 1 y = f y
  minor : ∀ x y, mix f a b p x y * mix f a b p 1 1 =
    mix f a b p x 1 * mix f a b p 1 y

theorem Calibrated.factor (h : Calibrated f a b p) (h₁ : f 1 = 1) (x y : G) :
    mix f a b p x y = f x * f y := by
  have he := h.minor x y
  rwa [h.left,h.left,h.right,h₁,mul_one] at he

private theorem shifted {z : G → ℝ} (hb : ∀ x, |f x| ≤ 1) (h₁ : f 1 = 1)
    (hz : ∀ x, z x = f (x*a⁻¹))
    (he : ∀ x y, (f (x*y) + f (x*m*y))/2 = z x * f y) : Replacement z m := by
  have bound (x : G) : |z x| ≤ 1 := by rw [hz]; exact hb _
  have restart (x y : G) : (z (x*y) + z (x*m*y))/2 = z x * z y := by
    rw [hz (x*y),hz (x*m*y),hz y,mul_assoc,mul_assoc (x*m)]
    exact he _ _
  refine ⟨bound,?_,restart⟩
  have ha : z a = 1 := by rw [hz,mul_inv_cancel,h₁]
  have hav := he a 1
  rw [mul_one,mul_one,h₁,ha] at hav
  have ham : f (a*m) = 1 :=
    by linarith [(abs_le.mp (hb a)).2,(abs_le.mp (hb (a*m))).2]
  have hbv := he (a*m) 1
  rw [mul_one,mul_one,ham,h₁] at hbv
  have hzm : 0 ≤ z (a*m) := by linarith [(abs_le.mp (hb (a*m*m))).1]
  have hz1 := restart a 1
  rw [mul_one,mul_one,ha] at hz1
  have hz2 := restart (a*m⁻¹) 1
  rw [mul_one,mul_one,inv_mul_cancel_right,ha] at hz2
  have hmul : z (a*m⁻¹) * z (a*m) = 1 := by
    linear_combination -2 * hz2 + 2 * z (a*m⁻¹) * hz1
  have ht := mul_le_mul_of_nonneg_right (abs_le.mp (bound (a*m⁻¹))).2 hzm
  rw [hmul,one_mul] at ht
  linarith [(abs_le.mp (bound (a*m))).2]

/-- Theorem 1A. The probabilities can initially include either endpoint.
Both moves fix the blank profile against every continuation. -/
theorem two_moves (hb : ∀ x, |f x| ≤ 1) (h₁ : f 1 = 1) (hi : IndependentProfiles f)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hc : Calibrated f a b p) :
    p = 1/2 ∧ Replacement f (a⁻¹*b) ∧
      (∀ x, f (x*a) = f x) ∧ (∀ x, f (x*b) = f x) := by
  have h := hc.factor h₁
  have hfair := forced_fair hb hi hp h h₁
  refine ⟨hfair,?_⟩
  let z (x : G) := f (x*a⁻¹)
  let m := a⁻¹*b
  have he (x y : G) : (f (x*y) + f (x*m*y))/2 = z x * f y := by
    have hx := h (x*a⁻¹) y
    rw [mix,hfair,inv_mul_cancel_right,mul_assoc x a⁻¹ b] at hx
    unfold m z
    linarith
  have hz : Replacement z m := shifted hb h₁ (a := a) (fun _ => rfl) he
  have ha : z a = 1 := by unfold z; rw [mul_inv_cancel,h₁]
  have hfix := hz.fixes_blank ha
  have heq : z = f := by
    funext x
    rw [← hfix x]
    unfold z
    rw [mul_inv_cancel_right]
  rw [heq] at hz hfix
  refine ⟨hz,hfix,?_⟩
  intro x
  have hx := hc.left x
  rw [mix,hfair,mul_one,mul_one,hfix] at hx
  linarith

end Distinctions.Comparison
