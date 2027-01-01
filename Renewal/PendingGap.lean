module

public import RenewalLaw
public import PendingSign

@[expose] public section

/-!
# How slowly must the pending sign mix?

M is the common scale of the normalized moments. P/M is twice the
continuation probability minus one, Q/M the squared response norm.
E/M is internal Dirichlet loss. D/M and F/M are the mean exit rate
and the exit-weighted squared response. The source and the mixing
estimate are inputs. No uniform exit rate is required.
-/
namespace PendingGap
open Seed

/-- In reversal coordinates the continuation contrast is the
odd squared norm minus the even squared norm. -/
theorem contrast {V : Type} (xs : List V) (B C : V → Int)
    (iso : Q xs C = Q xs B) :
    4*(-pair xs B C) + Q xs (fun x => B x + C x) =
      Q xs (fun x => B x - C x) ∧ -pair xs B C ≤ Q xs B := by
  have h := Q_nn xs (fun x => B x + C x)
  rw [Q_add,iso] at h
  rw [Q_add,Q_sub,iso]
  omega

/-- Completing the square for each binary exit in the classical
model. In tracial coordinates use the positive rate operators. -/
theorem exit_squares (l r z a b : Int) (pl : 0 ≤ l) (pr : 0 ≤ r) :
    2*a*b*(z*(l-r)) ≤ a*a*(l+r)+b*b*((l+r)*(z*z)) := by
  have h := Int.mul_nonneg pl (sq_nn (a-b*z))
  have k := Int.mul_nonneg pr (sq_nn (a+b*z))
  have e : a*a*(l+r)+b*b*((l+r)*(z*z)) - 2*a*b*(z*(l-r)) =
      l*sq (a-b*z)+r*sq (a+b*z) := by
    unfold sq
    renewal_poly
  omega

structure Response (M P Q E D F s g : Int) : Prop where
  scale : 0 < M
  rate : 0 < s
  gap : 0 ≤ g
  score : P ≤ Q
  damp : g*P ≤ E
  mean : D ≤ s*M
  unused : s*Q - F ≤ s*M-D
  square : ∀ a b : Int, 2*a*b*(E+F) ≤ a*a*D + b*b*F

variable {M P T E D F s g : Int}

/-- Taking the shift a/b gives a continuum of upper bounds.
Use 2a ≥ b so the missing-rate estimate has the right sign. -/
theorem shifted (h : Response M P T E D F s g)
    (a b : Int) (hb : 0 ≤ b) (hs : b ≤ 2*a) :
    (2*a*b*g + (2*a*b-b*b)*s)*P ≤ a*a*s*M := by
  have pos := Int.mul_nonneg
    (show 0 ≤ 2*a by omega) hb
  have k : 0 ≤ 2*a*b-b*b := by
    have e := Int.mul_le_mul_of_nonneg_right hs hb
    omega
  have sp := Int.mul_le_mul_of_nonneg_left h.score (Int.le_of_lt h.rate)
  have budget : s*P-F ≤ s*M-D := Int.le_trans (by omega) h.unused
  have x := Int.mul_le_mul_of_nonneg_left h.damp pos
  have y := Int.mul_le_mul_of_nonneg_left budget k
  have z := Int.mul_nonneg (sq_nn (a-b)) (show 0 ≤ s*M-D by have := h.mean; omega)
  have u := h.square a b
  have iden : a*a*s*M - (2*a*b*g + (2*a*b-b*b)*s)*P =
      (a*a*D+b*b*F - 2*a*b*(E+F)) +
      (2*a*b*E - 2*a*b*(g*P)) +
      ((2*a*b-b*b)*(s*M-D) - (2*a*b-b*b)*(s*P-F)) +
      sq (a-b)*(s*M-D) := by
    unfold sq
    renewal_poly
  omega

theorem slow (h : Response M P T E D F s g) (hg : g ≤ s) :
    (s+g)*(s+g)*P ≤ s*s*M := by
  have a := h.rate
  have b := h.gap
  have t := shifted h s (s+g) (by omega) (by omega)
  have e : (2*s*(s+g)*g + (2*s*(s+g)-(s+g)*(s+g))*s)*P =
      s*((s+g)*(s+g)*P) := by renewal_poly
  rw [e,show s*s*s*M = s*(s*s*M) by ac_rfl] at t
  exact Int.le_of_mul_le_mul_left t a

theorem fast (h : Response M P T E D F s g) :
    4*g*P ≤ s*M := by
  have t := shifted h 1 2 (by decide) (by decide)
  simpa using t

/-- At the rounded target, the true critical gap ratio lies in
(1545078,1545079) / 10^10. -/
theorem critical :
    (10^10+1545078)^2 * (10^9-2*154472) < (10:Nat)^20 * 10^9 ∧
    (10:Nat)^20 * 10^9 < (10^10+1545079)^2 * (10^9-2*154472) := by decide +kernel

end PendingGap
