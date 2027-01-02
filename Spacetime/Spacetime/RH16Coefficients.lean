module

public import Std

@[expose] public section

namespace ReturnHome.Coefficients
open Lean.Grind
set_option maxHeartbeats 1000000

/-! The equal-budget comparison is performed after series inversion.
The expansion and the identification of derivatives remain analytic inputs. -/
section Formal
variable {K : Type} [CommRing K]

/-- M = A w + B w², Q = P w + R w², w = u M + v M², to second order. -/
structure Jet (A B P R u v : K) : Prop where
  first : A*u = 1
  second : A*v + B*u^2 = 0

theorem leading (A B P R u v : K) (j : Jet A B P R u v) :
    A*(P*u)=P := by
  have := j.first
  grind

theorem second (A B P R u v : K) (j : Jet A B P R u v) :
    A^2*(P*v+R*u^2) = R-(P*u)*B := by
  obtain ⟨a,b⟩ := j
  grind

theorem compare (A B P R u v A' B' P' R' u' v' : K)
    (j : Jet A B P R u v) (j' : Jet A' B' P' R' u' v')
    (p : P*u=P'*u') (q : P*v+R*u^2=P'*v'+R'*u'^2) :
    P*A'=P'*A ∧ (R-P*u*B)*A'^2=(R'-P*u*B')*A^2 := by
  have a := leading _ _ _ _ _ _ j
  have b := leading _ _ _ _ _ _ j'
  have c := second _ _ _ _ _ _ j
  have d := second _ _ _ _ _ _ j'
  constructor
  · calc
      _ = A*(P*u)*A' := by rw [a]
      _ = _ := by rw [p]; grind
  · rw [← c, p, ← d, q]
    grind

/-- Cross-product test of the profile-dependent vacuum shift. -/
theorem first_failure (A P Z Y : K) :
    P*(A+Y)-P*(A+Z)=P*(Y-Z) := by grind

/-- The n-th coefficient in B'−κB, before multiplication by the
integrated correlation and division by n!. -/
def coeff (k x y : K) := k*x^2-2*x*y

theorem odd (k x y : K) (h : 2*y = k^2*x) :
    coeff k (k*x) y = 0 := by
  unfold coeff
  grind

theorem even (k x : K) :
    coeff k x (k*x) = -k*x^2 := by unfold coeff; grind

/-- Heat recurrence supplied for the even derivatives with multiplier a,
and proportional odd derivatives. -/
theorem derivatives (F : Nat → K) (a k : K)
    (h : ∀ n, F (2*(n+1)) = a*F (2*n))
    (g : ∀ n, F (2*n+1) = k*F (2*n))
    (h2 : 2*a=k^2) (n : Nat) :
    F (2*n)=a^n*F 0 ∧
    coeff k (F (2*n)) (F (2*n+1)) = -k*(a^n*F 0)^2 ∧
    coeff k (F (2*n+1)) (F (2*(n+1))) = 0 := by
  have p : F (2*n)=a^n*F 0 := by
    induction n with
    | zero => simp only [Nat.mul_zero]; grind
    | succ m ih => rw [h, ih, Lean.Grind.Semiring.pow_succ]; grind
  rw [g, h, p]
  exact ⟨rfl,even _ _,odd _ _ _ (by grind)⟩
end Formal

section Nonzero
variable {K : Type} [Field K]

theorem classical (f p y G H k : K)
    (nz : p≠0) (diff : G≠H) (rate : k*f=p)
    (same : -2*G*p*y+k*G*p^2 = -2*H*p*y+k*H*p^2) :
    2*f*y=p^2 := by
  have zero : (G-H)*p*(2*f*y-p^2)=0 := by
    calc
      _ = -f*((-2*G*p*y+k*G*p^2)-(-2*H*p*y+k*H*p^2)) := by clear same; grind
      _ = _ := by rw [same]; grind
  grind

theorem quantum_first (k x y : K) (h : k*x≠0)
    (zero : coeff k (k*x) y = 0) : 2*y=k^2*x := by
  unfold coeff at zero
  have : (k*x)*(k^2*x-2*y)=0 := by grind
  grind

theorem vacuum_obstruction (A P Z Y : K) (nz : P≠0) (diff : Z≠Y) :
    P*(A+Y)≠P*(A+Z) := by grind
end Nonzero

section Ordered
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open OrderedRing

def weighted : List (K × K) → K
  | [] => 0
  | (a,d)::xs => a^2*d + weighted xs

theorem nonnegative (xs : List (K × K)) (h : ∀ p ∈ xs, 0 ≤ p.2) :
    0 ≤ weighted xs := by
  induction xs with
  | nil => simp only [weighted]; grind
  | cons p xs ih =>
    obtain ⟨a,d⟩ := p
    have := ih (by intro p hp; exact h p (List.mem_cons_of_mem _ hp))
    have hd : 0 ≤ d := h (a,d) List.mem_cons_self
    have := mul_nonneg (sq_nonneg (a:=a)) hd
    rw [weighted]
    grind

theorem strict_tail (a d : K) (xs : List (K × K)) (ha : 0 < a)
    (hd : 0 < d) (h : ∀ p ∈ xs, 0 ≤ p.2) : 0 < weighted ((a,d)::xs) := by
  have := nonnegative xs h
  have := mul_pos (mul_pos ha ha) hd
  rw [weighted]
  grind
/-- Pointwise inequalities used in the bounded two-site variant.
The variables x and y stand for u and U, p for the derivative of u.
By symmetry it suffices here to take y nonnegative. -/
theorem bounded (k x y p : K) (lo : 0 ≤ k*y) (hi : k*y ≤ x)
    (der : 0 ≤ p*y) : 0 ≤ x^2-k^2*y^2+2*p*y := by
  have := mul_nonneg (show 0 ≤ x-k*y by grind) (show 0 ≤ x+k*y by grind)
  grind

theorem tail (k x y p : K) (y0 : 0 ≤ y) (k0 : 0 ≤ k) (hi : k*y ≤ x)
    (der : k*x ≤ 2*p) : x^2 ≤ x^2-k^2*y^2+2*p*y := by
  have := mul_le_mul_of_nonneg_left hi k0
  have := mul_le_mul_of_nonneg_left (show k^2*y ≤ 2*p by grind) y0
  grind

/-- Gaussian second moment lower bound from the Poincare estimate.
X = E[u²], Y = E[U²], D = 2 E[u' U]. -/
theorem integrated (k C X Y D F : K) (p : 0 ≤ D)
    (a : F^2 ≤ X) (b : Y ≤ C*X)
    (c : k^2*C ≤ 1) : -k^2*C*F^2 ≤ X-k^2*Y+D-F^2 := by
  have := mul_le_mul_of_nonneg_left b (sq_nonneg (a:=k))
  have := mul_le_mul_of_nonneg_left a (show 0 ≤ 1-k^2*C by grind)
  grind
theorem integrated_all (k C X Y D F : K) (p : 0 ≤ D)
    (a : F^2 ≤ X) (b : Y ≤ C*X) (c : k^2*Y ≤ X) :
    -k^2*C*F^2 ≤ X-k^2*Y+D-F^2 := by
  by_cases small : k^2*C ≤ 1
  · exact integrated k C X Y D F p a b small
  have := mul_le_mul_of_nonneg_left (show 1 ≤ k^2*C by grind) (sq_nonneg (a:=F))
  grind
end Ordered
#print axioms leading
#print axioms second
#print axioms compare
#print axioms first_failure
#print axioms odd
#print axioms even
#print axioms derivatives
#print axioms classical
#print axioms quantum_first
#print axioms vacuum_obstruction
#print axioms nonnegative
#print axioms strict_tail
#print axioms bounded
#print axioms tail
#print axioms integrated
#print axioms integrated_all
end ReturnHome.Coefficients
