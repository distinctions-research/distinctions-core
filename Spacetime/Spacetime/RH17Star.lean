module

public import Std

@[expose] public section

/-! Twice the on-site energy of an old or new loaded center.
x denotes the excess above the weighted neighbor mean. U is bias plus that mean.
z is the old star stiffness. a is a load and r is the fraction borne locally. -/
namespace ReturnHome17.Star
open Lean.Grind
set_option maxHeartbeats 1000000

section Energy
variable {K : Type} [CommRing K]
def d (z a r : K) : K := z+a*r^2
def cost (z a r x U : K) : K := z*x^2 + a*(U+r*x)^2

theorem complete (z a r x U : K) :
    d z a r * cost z a r x U = (d z a r*x+a*r*U)^2 + z*a*U^2 := by
  unfold cost d
  grind

theorem at_rest (z a r x U : K) (h : d z a r*x + a*r*U = 0) :
    d z a r * cost z a r x U = z*a*U^2 := by
  rw [complete, h]
  grind

theorem increment (z a r x U y : K) (h : d z a r*x + a*r*U = 0) :
    cost z a r (x+y) U - cost z a r x U = d z a r*y^2 := by
  unfold cost d at *
  grind

theorem endpoints (z a b : K) :
    a*d z b 0=b*d z a 1 ↔ a*z=b*(z+a) := by unfold d; grind

theorem cross_denom (z a b r t : K) :
    a*d z b t=b*d z a r ↔ z*(a-b)=a*b*(r^2-t^2) := by unfold d; grind

/-- Coordinates x_old=l*x_new+s*U, conjugate momentum pullback via transpose. -/
theorem pairing (x U p q l s : K) :
    p*(l*x+s*U)+q*U = (l*p)*x+(s*p+q)*U := by grind

theorem compose (x U l s m t : K) :
    l*(m*x+t*U)+s*U=(l*m)*x+(l*t+s)*U := by grind

theorem reflected (z a r x U : K) :
    cost z a (-r) (-x) U = cost z a r x U := by unfold cost; grind

theorem kinetic (x y l s : K) :
    (l*x+s*y)^2+y^2=l^2*x^2+2*l*s*x*y+(1+s^2)*y^2 := by grind

theorem determinant (l s : K) :
    l^2*(1+s^2)-(l*s)^2=l^2 := by grind
end Energy

section Compare
variable {K : Type} [Field K]

theorem tune (z a b r t x y U : K)
    (nz : z ≠ 0) (nu : U ≠ 0)
    (hx : d z a r*x+a*r*U=0) (hy : d z b t*y+b*t*U=0)
    (same : cost z a r x U = cost z b t y U) : a*d z b t=b*d z a r := by
  have q := at_rest z a r x U hx
  have w := at_rest z b t y U hy
  rw [same] at q
  have eq : z*(a*d z b t - b*d z a r)*U^2=0 := by
    calc
      _ = d z b t*(z*a*U^2)-d z a r*(z*b*U^2) := by grind
      _ = _ := by rw [← q, ← w]; grind
  grind

theorem unique (z a b c r t : K)
    (hb : a*d z b t=b*d z a r) (hc : a*d z c t=c*d z a r)
    (legal : d z a r-a*t^2 ≠ 0) : b=c := by
  unfold d at *
  have e : (z+a*r^2-a*t^2)*(b-c)=0 := by grind
  grind

/-- The center dilation can have either sign. -/
theorem match_map (z a b r t l s : K)
    (nl : l ≠ 0)
    (h : d z b t=l^2*d z a r)
    (k : d z a r*s + a*r = l⁻¹*(b*t)) (x U : K) :
    l*(d z a r*(l*x+s*U)+a*r*U)=d z b t*x+b*t*U := by
  have r₁ : l*(d z a r*s+a*r)=b*t := by rw [k]; grind
  clear k nl
  calc
    _ = l^2*d z a r*x+l*(d z a r*s+a*r)*U := by grind
    _ = _ := by rw [r₁,h]

theorem exact_pullback (z a b r t l s : K)
    (nz : d z a r ≠ 0) (nl : l ≠ 0)
    (h : d z b t=l^2*d z a r) (k : d z a r*s+a*r=l⁻¹*(b*t))
    (tuned : a*d z b t=b*d z a r) (x U : K) :
    cost z a r (l*x+s*U) U=cost z b t x U := by
  have hb : b=l^2*a := by rw [h] at tuned; grind
  have m := match_map z a b r t l s nl h k x U
  have hd : d z b t ≠ 0 := by rw [h]; grind
  have eq : d z b t*cost z a r (l*x+s*U) U=d z b t*cost z b t x U := by
    calc
      _ = l^2*(d z a r*cost z a r (l*x+s*U) U) := by rw [h]; grind
      _ = (l*(d z a r*(l*x+s*U)+a*r*U))^2+z*b*U^2 := by
        rw [complete, hb]; grind
      _ = _ := by rw [m,complete]
  grind

theorem boundary_load (z a b : K) (h : a*z=b*(z+a)) :
    b*(z+a)^2 = a*z*(z+a) ∧ b*(z+a) = a*z := by grind

end Compare
#print axioms complete
#print axioms at_rest
#print axioms increment
#print axioms endpoints
#print axioms cross_denom
#print axioms pairing
#print axioms compose
#print axioms reflected
#print axioms kinetic
#print axioms determinant
#print axioms tune
#print axioms unique
#print axioms match_map
#print axioms exact_pullback
#print axioms boundary_load
end ReturnHome17.Star
