module

public import Std

@[expose] public section

/-! The cleared covariance identity, local deficit, finite moment
uniqueness and scale recovery steps from band/Band.md. The inputs of
the inverse theorem are equality of moments on the finite union of
distinct normalized supports, with missing weights set to zero. -/
namespace ReturnHome18.Band
open Lean.Grind
set_option maxHeartbeats 1000000

section Algebra
variable {K : Type} [CommRing K]

/-- The real ordered-time covariance times z^4, using u = cos(z/2),
v = sin(z/2). The argument takes the integrated expressions as input. -/
theorem triangleSquare (z u v : K) (circle : u^2+v^2=1) :
    2*z^2*(1+(u^2-v^2)) + 8*(1-(u^2-v^2)) - 8*z*(2*u*v)
      = 4*(z*u-2*v)^2 := by grind

/-- Same and opposite signs differ by four times a covariance. -/
theorem signVariance (p q r : K) :
    (p+q+2*r)-(p+q-2*r)=4*r := by grind

theorem workBias (x c s v w : K) (sign : x*x=1) :
    s^2*w*v^2*(1-2*x*(-x)*c)-s^2*w*v^2*(1-2*x*x*c)
    =4*s^2*w*v^2*c := by grind

theorem earlyRatio (a b : K) (h : a=2*b) :
    a^2=4*b^2 := by grind

/-- Rank-one occupancy correction, after multiplying by the
denominator. q is the transported overlap. -/
theorem occupancy (s g q p r : K)
    (h : (1+s^2*g)*p=(1+s^2*g)*r-s^2*q^2) :
    (1+s^2*g)*(p-r)= -(s*q)^2 := by grind

end Algebra

section Inverse
variable {K : Type} [Field K]

def pw (x : K) : Nat → K
  | 0 => 1
  | n+1 => x * pw x n

def moment (f : K → K) (n : Nat) : List K → K
  | [] => 0
  | x :: xs => f x * pw x n + moment f n xs

theorem shift (a : K) (f : K → K) (n : Nat) (xs : List K) :
    moment (fun x => (x-a)*f x) n xs
      = moment f (n+1) xs-a*moment f n xs := by
  induction xs with
  | nil => simp only [moment]; grind
  | cons x xs ih =>
    simp only [moment, pw, ih]
    grind

theorem zeroWeight (f : K → K) (n : Nat) (xs : List K)
    (h : ∀ x ∈ xs, f x=0) : moment f n xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have z := h x (by simp)
    have w := ih (by intro y hy; exact h y (by simp [hy]))
    rw [moment, z, w]
    grind

/-- Finite Vandermonde implication over any field, by removing a node. -/
theorem signedUnique (xs : List K) (f : K → K) (hd : xs.Nodup)
    (h : ∀ n : Nat, n < xs.length → moment f n xs=0) :
    ∀ x ∈ xs, f x=0 := by
  induction xs generalizing f with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp hd
    have reduced : ∀ n : Nat, n < xs.length →
        moment (fun x => (x-a)*f x) n xs=0 := by
      intro n hn
      have r := shift a f n (a::xs)
      rw [h (n+1) (by simp; omega), h n (by simp; omega), moment] at r
      grind
    have tail : ∀ x ∈ xs, f x=0 := by
      intro x hx
      have e : (x-a)*f x=0 := ih _ nd reduced x hx
      have ne : x ≠ a := by intro z; rw [← z] at ha; exact ha hx
      grind
    have z := zeroWeight f 0 xs tail
    have r := h 0 (by simp)
    rw [moment, pw, z] at r
    intro x hx
    rcases List.mem_cons.mp hx with eq | inside
    · rw [eq]; grind
    · exact tail x inside

theorem diff (xs : List K) (f g : K → K) (n : Nat) :
    moment (fun x => f x-g x) n xs = moment f n xs - moment g n xs := by
  induction xs with
  | nil => simp only [moment]; grind
  | cons x xs ih =>
    simp only [moment,ih]
    grind

theorem finiteRigidity (xs : List K) (f g : K → K) (hd : xs.Nodup)
    (h : ∀ n : Nat, n < xs.length → moment f n xs=moment g n xs) :
    ∀ x ∈ xs, f x=g x := by
  have cancel : ∀ n : Nat, n < xs.length →
      moment (fun x => f x-g x) n xs=0 := by
    intro n hn
    rw [diff, h n hn]
    grind
  intro x hx
  have e : f x-g x=0 := signedUnique xs _ hd cancel x hx
  grind

theorem scale (r s p t u : K) (nz : p ≠ 0) (nr : r ≠ 0)
    (mass : r*p=s*p) (law : r^2*t=s^2*u) :
    r=s ∧ t=u := by grind

theorem multiplicity (x r s a b : K) (nz : x ≠ 0) (nr : r ≠ 0)
    (same : r=s) (eq : a*(r*x)=b*(s*x)) :
    a=b := by grind

end Inverse

#print axioms triangleSquare
#print axioms signVariance
#print axioms workBias
#print axioms earlyRatio
#print axioms occupancy
#print axioms shift
#print axioms zeroWeight
#print axioms signedUnique
#print axioms diff
#print axioms finiteRigidity
#print axioms scale
#print axioms multiplicity
end ReturnHome18.Band
