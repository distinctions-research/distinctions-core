module

public import Recharge
public import RenewalLaw

@[expose] public section

/-!
# Three members can balance. A fourth forces a discrepancy.

At fixed payloads the weights include the reports and all three
resident cells. The independent raw parities have the very same odds.
For four or more members use the three marginal tests in the note.
All inequalities on the four-pattern masses are denominator-cleared.
-/
namespace Collision.Bank

def unanimous (a b s : Bool) : Int := if a == b && a == s then 1 else 0

/-- With three members the current is a difference of a bounded
population observable. This holds even for adversarial supplies. -/
theorem three_gradient (a b s m u : Bool) :
    flow a b ⟨s,m⟩ u = unanimous a b (contact a b ⟨s,m⟩ u).1.report -
      unanimous a b s := by
  decide +revert

theorem permute_three (a b s : Bool) :
    unanimous a b s = unanimous s b a ∧ unanimous a b s = unanimous b a s := by
  decide +revert

def wt (a b : Int) (s : Bool) := if s then b else a

def threeWeight (a b : Int) (l r t u : Bool) :=
  (if l == r && t == l then a else b) * wt a b u

theorem triple_match (a b : Int) (l r t m u : Bool) :
    let q := contact l r ⟨t,m⟩ u
    threeWeight a b l r q.1.report q.2 = threeWeight a b l r t u := by
  cases l <;> cases r <;> cases t <;> cases u <;>
    simp [threeWeight,contact,write,wt,Int.mul_comm]

def density (a b : Int) (x : Scene) :=
  threeWeight a b x.left.data.report x.right.data.report x.target.data.report
    x.target.localBit * wt a b x.left.localBit * wt a b x.right.localBit *
    wt a b (parity x.rawL) * wt a b (parity x.rawR)

/-- Joint probability of an offer including raw bits, up to normalization. -/
theorem three_equilibrium (a b : Int) (x : Scene) :
    density a b (hit x) = density a b x := by
  rcases x with ⟨l,r,⟨⟨t,m⟩,u⟩,v,w⟩
  have e := triple_match a b l.data.report r.data.report t m u
  dsimp only at e
  simp only [density,hit,e,(parity_swap _ _).1,(parity_swap _ _).2.1]
  ac_rfl

/-- Measured minus-to-plus and plus-to-minus events with negative
readers or with mixed readers. Raw bits have no effect on these events. -/
theorem observed_flips (m u : Bool) :
    (contact false false ⟨false,m⟩ u).1.report = u ∧
    (contact false false ⟨true,m⟩ u).1.report = u ∧
    (contact false true ⟨false,m⟩ u).1.report = u ∧
    (contact false true ⟨true,m⟩ u).1.report = !u := by
  decide +revert

/-- x,y,z are the masses of a given four-report pattern together with
its complement, by minority size 0,1,2. Total mass is x+4y+3z.
a,b are the fresh and spent weights. -/
theorem eliminate (a b x y z : Int) :
    b*b*(a-b)*(x+4*y+3*z) =
      b*(a-b)*(b*x-a*y) - b*(a+7*b)*(b*y-a*z) +
      (a+b)*(a+3*b)*(b*(y-z)) := by
  renewal_poly

theorem four_obstruction {x y z a b : Int} (hb : 0 < b) (ha : b < a)
    (mass : 0 < x+4*y+3*z)
    (allNeg : b*x = a*y) (twoNeg : b*y = a*z) (mixed : b*y = b*z) :
    False := by
  have h := eliminate a b x y z
  rw [allNeg,twoNeg,Int.mul_sub b y z,mixed] at h
  simp only [Int.sub_self,Int.mul_zero,Int.sub_zero,Int.add_zero] at h
  exact (Int.ne_of_gt (Int.mul_pos (Int.mul_pos (Int.mul_pos hb hb)
    (show 0 < a-b by omega)) mass)) h

/-- For a 9:1 supply, each of three oriented tests has discrepancy
at most 3 times total variation. The factor ten clears the input law.
Here d is the total mass, t is total variation on the same scale. -/
theorem four_floor {x y z d t : Int}
    (mass : d = x+4*y+3*z)
    (allNeg : x-9*y ≤ 30*t) (twoNeg : -(y-9*z) ≤ 30*t)
    (mixed : y-z ≤ 30*t) : d ≤ 540*t := by
  omega

/-- Conditional algebra after 2 TV² ≤ log(9) J and log(9) < 11/5.
j, t and the pattern masses have common denominator d. -/
theorem all_sizes {x y z d t j : Int} (hd : 0 < d)
    (mass : d = x+4*y+3*z)
    (allNeg : x-9*y ≤ 30*t) (twoNeg : -(y-9*z) ≤ 30*t)
    (mixed : y-z ≤ 30*t)
    (entropy : 10*t*t ≤ 11*j*d) :
    d ≤ 320760*j := by
  have h := four_floor mass allNeg twoNeg mixed
  have sq := Int.mul_self_le_mul_self (Int.le_of_lt hd) h
  have u : 540*t*(540*t) = 291600*(t*t) := by renewal_poly
  rw [u] at sq
  by_cases e : d ≤ 320760*j
  · exact e
  · have bad := Int.mul_lt_mul_of_pos_right (Int.not_le.mp e) hd
    rw [Int.mul_assoc] at bad
    simp only [Int.mul_assoc] at entropy
    omega

end Collision.Bank
