module

public import Std

@[expose] public section

namespace Distinctions.C27
variable {V : Type}

def total : List V → (V → Rat) → Rat
  | [], _ => 0
  | i::is, f => f i + total is f

theorem total_constant (is : List V) (c : Rat) :
    total is (fun _ => c) = (is.length : Rat) * c := by
  induction is with
  | nil => simp [total]
  | cons i is ih => rw [total,ih,List.length_cons]; grind

theorem total_add (is : List V) (f g : V → Rat) :
    total is (fun i => f i + g i) = total is f + total is g := by
  induction is with
  | nil => simp [total]; grind
  | cons i is ih => simp only [total,ih]; grind

theorem total_sub (is : List V) (f g : V → Rat) :
    total is (fun i => f i - g i) = total is f - total is g := by
  induction is with
  | nil => simp [total]; grind
  | cons i is ih => simp only [total,ih]; grind

theorem total_mul (is : List V) (f : V → Rat) (c : Rat) :
    total is (fun i => c * f i) = c * total is f := by
  induction is with
  | nil => simp [total]
  | cons i is ih => simp only [total,ih]; grind

theorem total_mono (is : List V) (f g : V → Rat)
    (h : ∀ i ∈ is, f i ≤ g i) : total is f ≤ total is g := by
  induction is with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [total]
    grind

theorem square_nonneg (x : Rat) : 0 ≤ x^2 := by
  rw [show x^2 = x*x by grind]
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg h h
    grind



-- The occupation drift and the predictable square increment of a mode.
theorem square_drift (x t p m b a : Rat) (h : p-m=b) :
    (a*p)*((x-t)^2-x^2)+(a*m)*((x+t)^2-x^2) =
    -2*a*b*x*t+a*(p+m)*t^2 := by grind

-- Section 04, for any number of sites. f is occupation minus one.
theorem centered (xs : List V) (f : V → Rat) (s : Rat)
    (h : total xs f=(xs.length : Rat)*s) :
    total xs (fun i => (f i-s)^2) =
       total xs (fun i => (f i)^2) - (xs.length : Rat)*s^2 := by
  have e : ∀ i, (f i-s)^2 = (f i)^2 + s^2 - (2*s)*f i := by
    intro i
    grind
  simp only [e,total_sub,total_add,total_constant,total_mul,h]
  grind

theorem charged_site (z : Rat) (h : z = -1 ∨ z = 0 ∨ z = 1) :
    z^2 = (if z = -1 then (1:Rat) else 0) +
           (if z = 1 then (1:Rat) else 0) := by
  rcases h with k|k|k <;> rw [k] <;> grind

theorem flux_floor_identity (xs : List V) (f : V → Rat) (s r u flux : Rat)
    (h : total xs f=(xs.length : Rat)*s)
    (hsite : ∀ i, f i = -1 ∨ f i = 0 ∨ f i = 1)
    (hr : s = r ∨ s = -r)
    (hcount : total xs (fun i => if f i = -1 then (1:Rat) else 0) +
              total xs (fun i => if f i = 1 then (1:Rat) else 0) =
              (xs.length : Rat)*r+2*u)
    (htrace : flux = 2*total xs (fun i => (f i-s)^2)) :
     flux = 2*(xs.length : Rat)*r*(1-r)+4*u := by
  have eq := fun i => charged_site (f i) (hsite i)
  rw [centered xs f s h] at htrace
  simp only [eq,total_add] at htrace
  grind

-- Local neighbor estimate. d bounds weighted degree, w is the minimum
-- link weight, r is the ratio 12d/w. z is the drift of the mismatch bit.
theorem neighboring (u v z d w r : Rat)
    (hr : 0 ≤ r) (h : r*w=12*d)
    (hc : 0 ≤ u)
    (cases : v ≤ z ∨ (w ≤ u ∧ -8*d ≤ z ∧ v ≤ 4*d)) :
    v ≤ z + r*u := by
  rcases cases with t|t
  · have := Rat.mul_nonneg hr hc
    grind
  · have := Rat.mul_le_mul_of_nonneg_left t.1 hr
    grind

-- Along a chain of neighboring bonds the drifts inherit geometric weights.
def weighted (r : Rat) (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => f n+r*weighted r f n

theorem edge_chain (r : Rat) (f z : Nat → Rat) (hr : 0 ≤ r)
    (h : ∀ i, f (i+1) ≤ z i + r*f i) (n : Nat) :
    f n ≤ r^n*f 0 + weighted r z n := by
  induction n with
  | zero => simp [weighted]; grind
  | succ n ih =>
    have a := h n
    have b := Rat.mul_le_mul_of_nonneg_left ih hr
    rw [Rat.pow_succ,weighted]
    grind

theorem geometric_cost (r : Rat) (f : Nat → Rat)
    (hr : 1 ≤ r) (hf : ∀ i, f i ≤ 1) (n : Nat) :
    (r-1)*weighted r f n ≤ r^n-1 := by
  induction n with
  | zero => simp [weighted]; grind
  | succ n ih =>
    have a := Rat.mul_le_mul_of_nonneg_left ih (show 0 ≤ r by grind)
    have b := Rat.mul_le_mul_of_nonneg_left (hf n) (show 0 ≤ r-1 by grind)
    rw [Rat.pow_succ,weighted]
    grind

theorem fraction_identity (d z : Rat) :
    d*(1-d)+(1-2*d)*z-z^2=(d+z)*(1-(d+z)) := by grind

theorem patch_deficit (y g : Rat)
    (h : (y*(1-y) ≤ 0 ∧ 0 ≤ g) ∨ 1 ≤ g) :
    4*y*(1-y) ≤ g := by
  have := square_nonneg (2*y-1)
  grind

-- Section 09. Inputs include the generator inequalities derived by
-- heat integration in the paper. The output is the local certificate.
theorem local_certificate (v b z g γ w m u q h : Rat)
    (hw : 0 ≤ w)
    (hpatch : 4*(v+b*z-z^2) ≤ g)
    (hnoise : q ≤ -z^2+b*z+2*γ)
    (hedges : w*g ≤ m*u+h) :
    4*w*(v-2*γ) ≤ m*u+h-4*w*q := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hpatch hw
  have h2 := Rat.mul_le_mul_of_nonneg_left hnoise hw
  grind

-- A finite accountant for switches. The potential before the count is
-- V i and the intermediate value after the count is U i; B i is the
-- compensated error. W i is the charged control cost.
def accum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => accum f n + f n

theorem moving_price (j w b v u t : Nat → Rat)
    (hcount : ∀ i, t i ≤ j i + u i - v i + b i)
    (hswitch : ∀ i, u i - v (i+1) ≤ w i) (n : Nat) :
    accum t n ≤ accum j n + accum w n + accum b n + v n - v 0 := by
  induction n with
  | zero => simp [accum]; grind
  | succ n ih =>
    have a := hcount n
    have b' := hswitch n
    simp only [accum]
    grind

-- Ring and star potentials, sections 14 and 15.
def roof (r x : Rat) := x*(r-1-x)/2

theorem roof_drift (r x : Rat) :
    roof r (x-1)+roof r (x+1)-2*roof r x = -1 := by
  unfold roof
  grind

theorem roof_drop (r x : Rat) :
    8*roof r x + (2*x-r+1)^2 = (r-1)^2 := by
  unfold roof
  grind

theorem roof_even (k x : Rat) :
    roof (2*k+1) x ≤ roof (2*k+1) k := by
  have h := square_nonneg (x-k)
  unfold roof
  grind

theorem roof_odd (k x : Rat) (hi : x ≤ k ∨ k+1 ≤ x) :
    roof (2*k+2) x ≤ roof (2*k+2) k := by
  have t : 0 ≤ (x-k)*(x-k-1) := by
    rcases hi with h|h
    · have := Rat.mul_nonneg (show 0 ≤ k-x by grind) (show 0 ≤ k+1-x by grind)
      grind
    · exact Rat.mul_nonneg (by grind) (by grind)
  unfold roof
  grind

theorem ring_end (r a : Rat) (h : r*a ≤ 2) :
    a ≤ 1-a*roof r 1 := by
  unfold roof
  grind

theorem ring_inside (r a x : Rat) :
    -a*roof r (x-1)-a*roof r (x+1)+2*a*roof r x=a := by
  have h := roof_drift r x
  grind

theorem star_hub (r a d : Rat) (h : r*a=1+d) :
    1+d-(r-1)*a=a := by grind

theorem star_leaf (a d : Rat) (h : d ≤ 1) :
    a ≤ 1-(d-a) := by grind

-- Each directed switch contributes to at most two absolute imbalances.
theorem switch_price (incoming outgoing a : Rat)
    (hi : 0 ≤ incoming) (ho : 0 ≤ outgoing)
    (h : a=incoming-outgoing ∨ a=outgoing-incoming) :
    a ≤ incoming+outgoing := by grind


-- A simple configuration has all defects of the same sign. In this
-- sector an exactly filled region has no interior defects. The reversed
-- orientation is accounted for by ranging over all adjacent i,j.
def Filled (B D : V → Prop) := ∀ i, B i → ¬ D i
def Quiet (E : V → V → Prop) (B D : V → Prop) :=
  ∀ i j, E i j → B i → ¬ B j → (D i ↔ D j)
def Clear (E : V → V → Prop) (B D : V → Prop) :=
  ∀ i, B i → ¬ D i ∧ (∀ j, E i j → ¬ D j)

theorem closed_neighborhood (E : V → V → Prop) (B D : V → Prop) :
    Filled B D ∧ Quiet E B D ↔ Clear E B D := by
  constructor
  · rintro ⟨h,q⟩ i bi
    refine ⟨h i bi,?_⟩
    intro j ij dj
    by_cases bj : B j
    · exact h j bj dj
    · exact h i bi ((q i j ij bi bj).mpr dj)
  · intro h
    constructor
    · exact fun i bi => (h i bi).1
    · intro i j ij bi _
      have a := (h i bi).1
      have b := (h i bi).2 j ij
      exact ⟨fun di => False.elim (a di), fun dj => False.elim (b dj)⟩

theorem region_test (E : V → V → Prop) (allowed patterns : (V → Prop) → Prop) :
    (∀ D, patterns D → ∃ B, allowed B ∧ Filled B D ∧ Quiet E B D) ↔
    (∀ D, patterns D → ∃ B, allowed B ∧ Clear E B D) := by
  simp only [closed_neighborhood]

-- Counts in one cyclic placement. If each defect starts a run of
-- at most s+1 ordinary sites, the total length cannot exceed h*(s+2).
theorem ring_lengths (xs : List V) (run : V → Rat) (s : Rat)
    (h : ∀ i ∈ xs, run i ≤ s+1) :
    total xs run + (xs.length : Rat) ≤ (xs.length : Rat)*(s+2) := by
  have e := total_mono xs run (fun _ => s+1) h
  rw [total_constant] at e
  grind

-- Section 19A. Six occupation states ordered as in the table. The
-- action at 110 has singlet weight p and the action at 101 has weight q.
theorem three_site_certificate (t p q : Rat)
    (ht : 0 ≤ t) (hu : t ≤ 3/5)
    (hp : 0 ≤ p) (hq : q ≤ 1) :
    let a : Rat := 0
    let b := t
    let c := (1+t)/3
    let d := 10*t/9
    let e := -1/6+5*t/18
    let f := -1/6+5*t/6
    c ≤ (c-a)+2*p*(2+d+e-2*a) ∧
    c ≤ 1+c-b+2*q*(d+f-2*b) ∧
    c ≤ 1+a+b-2*c ∧
    c ≤ 2+2*(a+b-2*d) ∧
    c ≤ 2+2*(a-e) ∧
    c ≤ 2*(b-f) ∧
    b-a ≤ t ∧ a-b ≤ t ∧ e-f ≤ t ∧ f-e ≤ t := by
  have h1 := Rat.mul_nonneg hp
      (show 0 ≤ 2+10*t/9+(-1/6+5*t/18) by grind)
  have h2 := Rat.mul_nonneg (show 0 ≤ 1-q by grind)
      (show 0 ≤ 1/3+t/9 by grind)
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> grind

-- The stationary solution for a triplet at 110, singlet at 101.
theorem three_site_balance :
    let a : Rat := 6/15
    let b : Rat := 2/15
    let c : Rat := 4/15
    let d : Rat := 1/15
    let e : Rat := 0
    let f : Rat := 2/15
    a+b+c+d+e+f=1 ∧
    a=c+2*d+2*e ∧
    5*b=c+2*d+2*f ∧
    2*c=a+b ∧ 4*d=2*b ∧ 2*e=0 ∧ 2*f=2*b ∧
    b+c+2*d+2*e=8/15 ∧ a+4*b+c+2*d+2*f=24/15 := by
  dsimp
  grind


-- Section 20B. A change of membership exactly offsets the net transfer
-- through the old cut if both the old region and the new region are full.
theorem role_identity (xs : List V) (b c f g : V → Rat)
    (h0 : total xs (fun i => b i*(f i-1)) = 0)
    (h1 : total xs (fun i => c i*(g i-1)) = 0) :
    total xs (fun i => b i*(g i-f i)) +
    total xs (fun i => (c i-b i)*(g i-1)) = 0 := by
  have h : ∀ i, b i*(g i-f i) + (c i-b i)*(g i-1) =
                       c i*(g i-1) - b i*(f i-1) := by
    intro i
    grind
  rw [← total_add]
  simp only [h,total_sub,h1,h0]
  grind

#print axioms total_constant
#print axioms total_add
#print axioms total_sub
#print axioms total_mul
#print axioms total_mono
#print axioms square_nonneg
#print axioms square_drift
#print axioms centered
#print axioms charged_site
#print axioms flux_floor_identity
#print axioms neighboring
#print axioms edge_chain
#print axioms geometric_cost
#print axioms fraction_identity
#print axioms patch_deficit
#print axioms local_certificate
#print axioms moving_price
#print axioms roof_drift
#print axioms roof_drop
#print axioms roof_even
#print axioms roof_odd
#print axioms ring_end
#print axioms ring_inside
#print axioms star_hub
#print axioms star_leaf
#print axioms switch_price
#print axioms closed_neighborhood
#print axioms region_test
#print axioms ring_lengths
#print axioms three_site_certificate
#print axioms three_site_balance
#print axioms role_identity
end Distinctions.C27
