module

public import RenewalLaw

@[expose] public section

/-!
# A reversible population movie can conceal a persistent current

If the two readers are unobserved the rate of changing a particular
negative report is a function of the number of other positives. Its
reverse only uses the number of other negatives. At the reversible
weights below those two fluxes coincide. Recording the readers resolves
a strictly positive contribution whenever both kinds are available.
-/
namespace Collision

def rate (a b n x : Int) := b*pairs n + (a-b)*x*(x-1)
def productRate (a b n : Int) : Nat → Int
  | 0 => 1
  | i+1 => productRate a b n i * rate a b n i

/-- Weight of an individual configuration with fixed payloads.
The histogram also has a binomial multiplicity. -/
def weight (a b n : Int) (x y : Nat) :=
  productRate a b n x * productRate a b n y

theorem detailed (a b n : Int) (x y : Nat) :
    weight a b n x (y+1) * rate a b n x =
    weight a b n (x+1) y * rate a b n y := by
  unfold weight
  rw [productRate,productRate]
  ac_rfl

theorem slot_rate (a b x y : Int) :
    rate a b (x+y+1) x =
    a*x*(x-1)+b*y*(y-1)+2*b*x*y := by
  unfold rate pairs; renewal_poly

/-- Two different reader selections can make the same physical change
of report. At equilibrium of the reports the forward minus reverse
traffic through the agreeing positive readers has this factorization. -/
theorem resolved (a b x y : Int) :
    a * rate a b (x+y+1) y - b * rate a b (x+y+1) x =
      (a-b)*((a+b)*y*(y-1)+2*b*x*y) := by
  unfold rate pairs; renewal_poly

theorem positive_factor {a b x y : Int} (fresh : b < a) (leak : 0 < b)
    (sx : 2 ≤ x) (sy : 1 ≤ y) :
    0 < x*(x-1)*(a * rate a b (x+y+1) y - b * rate a b (x+y+1) x) := by
  rw [resolved]
  have l : 0 ≤ (a+b)*y*(y-1) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have r : 0 < 2*b*x*y := Int.mul_pos
    (Int.mul_pos (Int.mul_pos (by decide) leak) (by omega)) (by omega)
  exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (Int.mul_pos (by omega) (by omega))

/-- Two contacts return the same target to its original state.
The first reads two positive reports. The second reads opposite
reports. The latter fires only on a spent cell. -/
theorem closed_word (z : Member) (hz : z.report = false) :
    let s := contact true true z false
    let t := contact true false s.1 true
    t.1 = z ∧ s.2 = true ∧ t.2 = true ∧
    flow true true z false + flow true false s.1 true = 1 := by
  rcases z with ⟨x,m⟩
  decide +revert

/-- At a disagreement, repair followed by neutral damage has weight
a b. The reversed path has weight b b. No conditional discard. -/
def pathWeight (a b : Int) (us : List Bool) :=
  (us.map fun u => if u then b else a).foldr (· * ·) 1

theorem cycle_odds (a b : Int) :
    pathWeight a b [false,true] = a*b ∧ pathWeight a b [true,true] = b*b := by
  simp [pathWeight]

end Collision
