module

public import RankRisk

@[expose] public section

/-!
# Changing the sampling law in an eight-label handoff

A reversible marked star has an idle state and eight pending labels.
In units of the common normalization, each reflected pair has pending
weight a+b, failure mass 2ab/(a+b). A rate multiplier changes the
distribution at starts but leaves the pending ensemble unchanged when
both incident fluxes are multiplied. The calculation below takes the
reflected endpoint model as input.
-/
namespace ServiceClock
open RankRisk Seed

/-- The two affine costs need only be ordered. They can be signed
after subtracting a target error and multiplying by a local rate. -/
theorem signed_cost {X Y U W f g : Nat → Int} {n : Nat}
    (low : ∀ k, k ≤ n → total U k ≤ total X k)
    (high : ∀ k, k ≤ n → total Y k ≤ total W k)
    (xmass : total X n = total U n) (ymass : total W n = total Y n)
    (desc : ∀ i j, i ≤ j → j < n → f j ≤ f i)
    (asc : ∀ i j, i ≤ j → j < n → g i ≤ g j) :
    risk U f n + risk W g n ≤ risk X f n + risk Y g n := by
  have one := abel (t := f (n-1)) low desc
    (fun i hi => desc i (n-1) (by omega) (by omega))
  have two := abel (f := fun i => -g i) (t := -g (n-1)) high
    (fun i j a c => Int.neg_le_neg (asc i j a c))
    (fun i h => Int.neg_le_neg (asc i (n-1) (by omega) (by omega)))
  rw [xmass,Int.sub_self,Int.zero_mul] at one
  rw [ymass,Int.sub_self,Int.zero_mul,risk_neg,risk_neg] at two
  omega

def weight (i : Nat) : Int := 9^i + 9^(7-i)
def scale : Int := 1503031032063450
def err (i : Nat) : Int := 2*9^7*(scale / weight i)
def margin (i : Nat) : Int := 10^9*err i - 154472*scale*weight i

theorem exact (i : Nat) (h : i < 4) :
    weight i * err i = 2*9^i*9^(7-i)*scale ∧
    0 < weight i ∧ (margin i < 0 ↔ i < 2) ∧ margin i ≠ 0 := by
  have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases a with rfl|rfl|rfl|rfl <;> decide +kernel

def weighted (a b c d : Int) (f : Nat → Int) :=
  a*f 0 + b*f 1 + c*f 2 + d*f 3

theorem balance (a b c d : Int) :
    weighted a b c d margin =
      10^9*weighted a b c d err - 154472*scale*weighted a b c d weight := by
  unfold weighted margin
  renewal_poly

/-- The optimal clock is fast at both outside pairs, slow at both
inside pairs. This is an exact comparison at the stated target. -/
theorem threshold (lo hi : Int) :
    weighted hi hi lo lo margin =
      239112000*(9200766395141137431*lo - 5034551715903016169*hi) := by
  unfold weighted
  rw [← Int.mul_add, Int.add_assoc (hi * _), ← Int.mul_add]
  have x : margin 0 + margin 1 = -1203821729893002002201928000 := by decide +kernel
  have y : margin 2 + margin 3 = 2200013654274987653401272000 := by decide +kernel
  rw [x,y]
  omega

theorem best (a b c d lo hi : Int)
    (u : a ≤ hi) (v : b ≤ hi) (w : lo ≤ c) (z : lo ≤ d) :
    weighted hi hi lo lo margin ≤ weighted a b c d margin := by
  have e (i : Nat) (h : i < 2) : margin i ≤ 0 := by
    have r := (exact i (by omega)).2.2.1.mpr h
    omega
  have f (i : Nat) (h : 2 ≤ i) (k : i < 4) : 0 ≤ margin i := by
    have r := (exact i k).2.2.1
    omega
  have A := Int.mul_le_mul_of_nonpos_right u (e 0 (by decide))
  have B := Int.mul_le_mul_of_nonpos_right v (e 1 (by decide))
  have C := Int.mul_le_mul_of_nonneg_right w (f 2 (by decide) (by decide))
  have D := Int.mul_le_mul_of_nonneg_right z (f 3 (by decide) (by decide))
  unfold weighted
  omega

theorem feasible (lo hi : Int) (ord : lo ≤ hi) :
    (∃ a b c d, (lo ≤ a ∧ a ≤ hi) ∧ (lo ≤ b ∧ b ≤ hi) ∧
      (lo ≤ c ∧ c ≤ hi) ∧ (lo ≤ d ∧ d ≤ hi) ∧ weighted a b c d margin < 0) ↔
       9200766395141137431*lo < 5034551715903016169*hi := by
  constructor
  · rintro ⟨a,b,c,d,A,B,C,D,h⟩
    have q := best a b c d lo hi A.2 B.2 C.1 D.1
    rw [threshold] at q
    omega
  · intro h
    exact ⟨hi,hi,lo,lo,⟨ord,by omega⟩,⟨ord,by omega⟩,
      ⟨by omega,ord⟩,⟨by omega,ord⟩,by rw [threshold]; omega⟩

theorem clock_change :
    weighted 1 1 1 1 margin > 0 ∧ weighted 2 2 1 1 margin < 0 ∧
    weighted 2 2 1 1 err * 134458393355305750 =
      19033382865051 * scale * weighted 2 2 1 1 weight := by decide +kernel

/-- Two minimizing affine forms at sites of strictly increasing
posterior must be ordered in opposite ways. Reuse one minimizer
on ties. This avoids a differentiability assumption at rate changes. -/
theorem ordered_costs (x y u v f g h k : Int)
    (px : 0 ≤ x) (py : 0 ≤ y) (pu : 0 ≤ u) (pv : 0 ≤ v)
    (ord : x*v < u*y) (left : x*f + y*g ≤ x*h + y*k)
    (right : u*h + v*k ≤ u*f + v*g) : h ≤ f ∧ g ≤ k := by
  have gain (a b : Int) (pa : 0 ≤ a) (pb : 0 ≤ b) :
      a*((x*f + y*g)-(x*h + y*k)) + b*((u*h + v*k)-(u*f + v*g)) ≤ 0 := by
    have r := Int.mul_nonpos_of_nonneg_of_nonpos pa
      (show (x*f + y*g)-(x*h + y*k) ≤ 0 by omega)
    have t := Int.mul_nonpos_of_nonneg_of_nonpos pb
      (show (u*h + v*k)-(u*f + v*g) ≤ 0 by omega)
    omega
  have a := gain v y pv py
  have b := gain u x pu px
  have eq1 : v*((x*f + y*g)-(x*h + y*k)) + y*((u*h + v*k)-(u*f + v*g))
      = (u*y-x*v)*(h-f) := by renewal_poly
  have eq2 : u*((x*f + y*g)-(x*h + y*k)) + x*((u*h + v*k)-(u*f + v*g))
      = (u*y-x*v)*(g-k) := by renewal_poly
  rw [eq1] at a
  rw [eq2] at b
  have pos : 0 < u*y-x*v := by omega
  constructor
  · by_cases w : h ≤ f
    · exact w
    · have := Int.mul_pos pos (show 0 < h-f by omega)
      omega
  · by_cases w : g ≤ k
    · exact w
    · have := Int.mul_pos pos (show 0 < g-k by omega)
      omega

/-- With reflected profiles (x,y) and (y,x), the same-label
failure flux is proportional to 2xy, after clearing x+y. -/
theorem reflected_flux (x y rate : Int) :
    (rate*x)*y + (rate*y)*x = rate*(2*x*y) ∧
    (rate*x)*(x+y) + (rate*y)*(x+y) = rate*(x+y)*(x+y) := by
  constructor <;> renewal_poly

end ServiceClock
