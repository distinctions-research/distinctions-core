module

public import Std

@[expose] public section

namespace Distinctions.C26.Count

-- n is twice the spin.  This score is four times the Casimir.
def C (n : Rat) := n * (n + 2)

theorem triplet_mass (n : Rat) :
    (n-1)+(n+1)+(n+3) = 3*(n+1) := by grind

theorem triplet_step (n : Rat) :
    (n-1)*C (n-2) + (n+1)*C n + (n+3)*C (n+2)
      = 3*(n+1)*(C n + 8) := by
  unfold C
  grind

-- At zero only spin one is allowed.
theorem zero_step : C 2 = C 0 + 8 := by unfold C; grind

theorem late_step (n p : Rat) :
    (1-p)*C n + p*(C n + 8) = C n + 8*p := by grind

-- The Bell basis weights w, x, y, z are respectively the singlet,
-- the two transverse flips, and the relative sign flip.
theorem pair_increment (w x y z : Rat) (h : w+x+y+z=1) :
    2*x+2*y+2*z = 2*(1-w) := by grind

theorem transverse_bounds (x y z : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x+y+z ≤ x+y+2*z ∧ x+y+2*z ≤ 2*(x+y+z) := by grind

-- Expectations at finite rounds.  Charge is the increment of squared spin.
def cum (f : Nat → Rat) : Nat → Rat
 | 0 => 0
 | n+1 => cum f n + f n

theorem balance (charge cost : Nat → Rat)
    (step : ∀ i, charge (i+1) = charge i + 2 * cost i) (n : Nat) :
    charge n = charge 0 + 2 * cum cost n := by
  induction n with
  | zero => simp only [cum]; grind
  | succ k ih => rw [step,ih,cum]; grind

theorem finite_price (charge cost : Nat → Rat) (cap : Rat)
    (step : ∀ i, charge (i+1) = charge i + 2 * cost i)
    (bound : ∀ i, charge i ≤ cap) (n : Nat) :
    2 * cum cost n ≤ cap - charge 0 := by
  have h := bound n
  rw [balance charge cost step n] at h
  grind

theorem hot_count (L p n s : Rat)
    (init : 4*(2*L-1)*s = 3*L^2)
    (closed : 4*s + 8*p*n = C L) :
    4*p*(2*L-1)*n = L*(L^2-1) := by
  unfold C at closed
  have h := congrArg (fun t => (2*L-1)*t) closed
  grind

-- The trimer wait in units u = exp(-2 gamma t).
theorem trimer (u : Rat) :
    (-2*u + 2*u^2) + (1-u^2) + (2*u+2*u^2) = 1+3*u^2 ∧
    (-2*u + 2*u^2)^2 + (1-u^2)^2 + (2*u+2*u^2)^2 = (1+3*u^2)^2 := by grind

theorem alarm (u : Rat) (h : 3*u=1) :
    9*(u+3*u^3)=4 ∧ 3*(-2*u+2*u^2) = -(1+3*u^2) ∧
    3*(1-u^2)=2*(1+3*u^2) ∧ 3*(2*u+2*u^2)=2*(1+3*u^2) := by
  have hh := congrArg (fun t => t*t) h
  have hhh := congrArg (fun t => t*t*t) h
  grind

theorem two_site (s b f g w : Rat) (norm : s+b=1)
    (fs : f ≤ s) (gp : 0 ≤ g) (fixed : 3*w=3*f+b-g) :
    3*w-1 ≤ 2*(f+g) := by grind

-- Integrated damped two-mode amplitudes.  a is half the bare rate.
theorem overlap (a g h x y z t : Rat)
    (e1 : 1=2*a*x+g*y+h*z) (e2 : a*y=g*x-h*t)
    (e3 : a*z=h*x-g*t) (e4 : g*z+h*y=0) :
    a*(g*g+h*h) = (2*a*a*(g*g+h*h)+(g*g-h*h)^2)*x := by
  have r : (g*g+h*h)*t=2*g*h*x := by
    have q := congrArg (fun k => a*k) e4
    have u := congrArg (fun k => h*k) e2
    have v := congrArg (fun k => g*k) e3
    grind
  have s : a=2*a*a*x+(g*g+h*h)*x-2*g*h*t := by
    have q := congrArg (fun k => a*k) e1
    have u := congrArg (fun k => g*k) e2
    have v := congrArg (fun k => h*k) e3
    grind
  have u := congrArg (fun k => (g*g+h*h)*k) s
  have v := congrArg (fun k => 2*g*h*k) r
  grind

#print axioms triplet_mass
#print axioms triplet_step
#print axioms zero_step
#print axioms late_step
#print axioms pair_increment
#print axioms transverse_bounds
#print axioms balance
#print axioms finite_price
#print axioms hot_count
#print axioms trimer
#print axioms alarm
#print axioms two_site
#print axioms overlap
end Distinctions.C26.Count
