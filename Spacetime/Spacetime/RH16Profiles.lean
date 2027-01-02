module

public import Std

@[expose] public section

namespace ReturnHome.Profiles
open Lean.Grind
set_option maxHeartbeats 1000000

/-! f,p denote values of a bare energy function and its first derivative
at the actual sample z. Self response G and background s are inputs. -/
section Profile
variable {K : Type} [CommRing K]

structure AtRest (G s w z f p q M : K) : Prop where
  sample : z = s - G*q
  source : q = w*p
  energy : 2*M = 2*w*f + G*q^2

theorem rescale (G s w z f p q M : K) (h : AtRest G s w z f p q M) :
    AtRest 1 s (G*w) z f p (G*q) (G*M) := by
  obtain ⟨a,b,c⟩ := h
  constructor <;> grind

theorem ratio (G s w z f p q M k : K) (h : AtRest G s w z f p q M)
    (hQ : q = k*M) :
    w*((2-k*(s-z))*p-2*k*f) = 0 := by
  obtain ⟨a,b,c⟩ := h
  grind

theorem square (G s w z a b q M : K)
    (h : AtRest G s w z ((a+b*z)^2) (2*b*(a+b*z)) q M) :
    (a+b*s)*q = 2*b*M ∧
    (1+2*b^2*w*G)*q = 2*b*w*(a+b*s) ∧
    (1+2*b^2*w*G)*(2*M) = 2*w*(a+b*s)^2 := by
  obtain ⟨t,u,v⟩ := h
  have hr : (a+b*s)*q = 2*b*M := by grind
  constructor
  · exact hr
  constructor
  · grind
  · calc
      _ = 2*M + 2*b*w*G*((a+b*s)*q) := by rw [hr]; grind
      _ = _ := by grind

theorem zero_coupling (G s w z a q M : K)
    (h : AtRest G s w z a 0 q M) : q=0 ∧ z=s ∧ 2*M=2*w*a := by
  obtain ⟨a,b,c⟩ := h
  grind

/-- A dilation identity propagates along any finite chain.
The limit and continuity step is separate. -/
theorem iterate_ratio (R : K → K) (r t : K) (n : Nat)
    (h : ∀ j : Nat, j < n → R (r^j*t) = R (r*(r^j*t))) :
    R t = R (r^n*t) := by
  induction n with
  | zero => congr 1; grind
  | succ k ih =>
    have u := ih (by intro j hj; exact h j (by omega))
    have v := h k (by omega)
    exact u.trans (v.trans (congrArg R (by rw [Lean.Grind.Semiring.pow_succ]; grind)))
end Profile

section Inverse
variable {K : Type} [Field K]

theorem local_equation (G s w z f p q M k : K) (h : AtRest G s w z f p q M)
    (hQ : q = k*M) (nz : w ≠ 0) :
    (2-k*(s-z))*p = 2*k*f := by
  have r := ratio G s w z f p q M k h hQ
  grind

/-- Comparing two scaled copies at a single equal budget, written as
cross products to avoid any division by the physical charge. -/
theorem twins (G H M q : K) (R : K → K)
    (ha : G*q=R (G*M)*(G*M)) (hb : H*q=R (H*M)*(H*M))
    (g : G ≠ 0) (h : H ≠ 0) (m : M ≠ 0) :
    R (G*M) = R (H*M) := by
  have u : q=R (G*M)*M := by grind
  have v : q=R (H*M)*M := by grind
  grind
end Inverse

/-! T is the shifted background s+a/b in the nonzero-slope case.
u and v are the screened charge responses to unit T of isolated regions.
d is a scalar cross-Green entry. -/
section Pair
variable {K : Type} [CommRing K]

def det (u v d : K) := 1-u*v*d^2

theorem responses (u v d T q r : K)
    (a : q=u*(T-d*r)) (b : r=v*(T-d*q)) :
    det u v d*q = T*u*(1-v*d) ∧ det u v d*r = T*v*(1-u*d) := by
  have ha : q-u*(T-d*r) = 0 := by rw [a]; grind
  have hb : r-v*(T-d*q) = 0 := by rw [b]; grind
  unfold det
  constructor
  · calc
      _ = T*u*(1-v*d)+(q-u*(T-d*r))-u*d*(r-v*(T-d*q)) := by grind
      _ = _ := by rw [ha,hb]; clear a b ha hb; grind
  · calc
      _ = T*v*(1-u*d)+(r-v*(T-d*q))-v*d*(q-u*(T-d*r)) := by grind
      _ = _ := by rw [ha,hb]; clear a b ha hb; grind

theorem interaction (u v d T q r M M₀ : K)
    (a : q=u*(T-d*r)) (b : r=v*(T-d*q))
    (c : 2*M=T*(q+r)) (e : 2*M₀=T^2*(u+v)) :
    det u v d * (2*(M-M₀)) = -d*(T*u)*(T*v)*(2-d*(u+v)) := by
  obtain ⟨p,s⟩ := responses u v d T q r a b
  clear a b
  calc
    _ = det u v d * (2*M-2*M₀) := by clear p s c e; grind
    _ = T*(det u v d*q + det u v d*r) - det u v d*(2*M₀) := by rw [c]; clear p s c e; grind
    _ = _ := by rw [p,s,e]; clear p s e c; unfold det; grind

theorem residual (u v d T q r M M₀ : K)
    (a : q=u*(T-d*r)) (b : r=v*(T-d*q))
    (c : 2*M=T*(q+r)) (e : 2*M₀=T^2*(u+v)) :
    det u v d * (2*(M-M₀+d*(T*u)*(T*v))) =
      d^2*(T*u)*(T*v)*(u+v-2*d*u*v) := by
  have h := interaction u v d T q r M M₀ a b c e
  clear a b c e
  calc
    _ = det u v d * (2*(M-M₀)) + det u v d * (2*d*(T*u)*(T*v)) := by grind
    _ = _ := by rw [h]; unfold det; grind
end Pair

#print axioms rescale
#print axioms ratio
#print axioms square
#print axioms zero_coupling
#print axioms iterate_ratio
#print axioms local_equation
#print axioms twins
#print axioms responses
#print axioms interaction
#print axioms residual
end ReturnHome.Profiles
