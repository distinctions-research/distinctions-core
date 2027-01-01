module

public import Traffic

@[expose] public section

/-!
# Two duties may share contacts

Two signed detectors can credit the same physical transition. Their
overlap is the sum of gross traffic times the product of the two
credits. Equal signs add and opposite signs subtract. The second
detector can require extra asymmetry only through the component of
its current that is not predicted by its overlap with the first.
-/
namespace Traffic
open Seed
variable {α : Type}

/-- Remove the projection onto d, multiplying by its squared norm
to avoid division. This is defined even for a zero detector. -/
def remove (xs : List α) (d f : α → Int) (x : α) :=
  Q xs d * f x - pair xs d f * d x

theorem commute_pair (xs : List α) (f g : α → Int) :
    pair xs f g = pair xs g f := by simp only [pair,Int.mul_comm]

theorem pair_first (xs : List α) (f g h : α → Int) (a b : Int) :
    pair xs (fun x => a*f x - b*g x) h = a*pair xs f h - b*pair xs g h := by
  simp only [pair,Int.sub_mul,Int.mul_assoc,sum_sub,sum_mul]

theorem remove_orthogonal (xs : List α) (d f : α → Int) :
    pair xs (remove xs d f) d = 0 := by
  unfold remove
  rw [pair_first,commute_pair xs f d]
  change Q xs d * pair xs d f - pair xs d f * Q xs d = 0
  rw [Int.mul_comm,Int.sub_self]

theorem removed_product (xs : List α) (d f g : α → Int) :
    pair xs (remove xs d f) (remove xs d g) =
      Q xs d * (Q xs d * pair xs f g - pair xs d f * pair xs d g) := by
  rw [commute_pair]
  unfold remove
  rw [pair_first]
  have zero := remove_orthogonal xs d f
  unfold remove at zero
  rw [commute_pair xs d (fun x => Q xs d * f x - pair xs d f * d x),zero,Int.mul_zero,Int.sub_zero,commute_pair xs g,pair_first]

theorem removed_norm (xs : List α) (d f : α → Int) :
    Q xs (remove xs d f) = Q xs d * (Q xs d * Q xs f - sq (pair xs d f)) :=
  removed_product xs d f f

/-- Exact denominator for the second test. It vanishes when the
detectors are parallel, forcing the residual current to be zero. -/
theorem conditional_cs (xs : List α) (d f g : α → Int) :
    sq (Q xs d * pair xs f g - pair xs d f * pair xs d g) ≤
    (Q xs d * Q xs f - sq (pair xs d f)) * (Q xs d * Q xs g - sq (pair xs d g)) := by
  by_cases p : 0 < Q xs d
  · have k := cs xs (remove xs d f) (remove xs d g)
    rw [removed_product,product_sq,removed_norm,removed_norm] at k
    apply Int.le_of_mul_le_mul_left _ (Int.mul_pos p p)
    have cm (a b c : Int) : (a*b)*(a*c) = (a*a)*(b*c) := by ac_rfl
    rw [cm] at k
    exact k
  · have n := Q_nn xs d
    have z : Q xs d = 0 := by omega
    have van (u : α → Int) : pair xs d u = 0 := by
      have a := cs xs d u
      rw [z,Int.zero_mul] at a
      have b := sq_nn (pair xs d u)
      have k : sq (pair xs d u) = 0 := by omega
      exact (Int.mul_eq_zero.mp k).elim id id
    simp [z,van,sq]

namespace Table
variable (M : Table α)

def overlap (xs : List α) (d e : α → Int) := pair (M.units xs) d e

theorem overlap_credits (xs : List α) (d e : α → Int) :
    M.overlap xs d e = S xs (fun x => (M.gross x : Int) * (d x * e x)) :=
  M.weighted xs _

/-- Write A, B for the two loads, O for their overlap, I, J for
q times the two currents, and C for the scaled cost. Then
(AJ - OI)² ≤ (AB - O²)(AC - I²), with no disjointness hypothesis. -/
theorem joint_limit {xs : List α} {q : Int} {r : α → Int}
    (h : M.Exact xs q r) (d e : α → Int) :
    sq (M.load xs d * (q * M.signed xs e) - M.overlap xs d e * (q * M.signed xs d)) ≤
      (M.load xs d * M.load xs e - sq (M.overlap xs d e)) *
      (M.load xs d * M.cost xs r - sq (q * M.signed xs d)) := by
  have k := conditional_cs (M.units xs) d e r
  rw [commute_pair _ e r,commute_pair _ d r,M.readout h e,M.readout h d] at k
  exact k

theorem disjoint_limit {xs : List α} {q : Int} {r : α → Int}
    (h : M.Exact xs q r) (d e : α → Int) (p : 0 < M.load xs d)
    (apart : M.overlap xs d e = 0) :
    M.load xs e * sq (q * M.signed xs d) + M.load xs d * sq (q * M.signed xs e) ≤
      M.load xs d * (M.load xs e * M.cost xs r) := by
  have k := M.joint_limit h d e
  rw [apart,Int.zero_mul,Int.sub_zero,product_sq,
    show sq 0 = 0 by decide,Int.sub_zero] at k
  rw [show sq (M.load xs d) = M.load xs d * M.load xs d by rfl] at k
  rw [Int.mul_assoc,Int.mul_assoc] at k
  have t := Int.le_of_mul_le_mul_left k p
  rw [Int.mul_sub,Int.mul_left_comm] at t
  omega

/-- If the unlabelled current cancels, a subchannel with unit
credits has to be compensated by its complement. Here B is the
subchannel load and A is total traffic. Thus each nonzero subcurrent
costs at least J²/B + J²/(A-B) in the corresponding unscaled units. -/
theorem hidden_current {xs : List α} {q : Int} {r : α → Int}
    (h : M.Exact xs q r) (p : 0 < M.volume xs) (cancel : M.net xs = 0)
    (d : α → Int) (binary : ∀ x ∈ xs, d x = 0 ∨ d x = 1) :
    M.volume xs * sq (q*M.signed xs d) ≤
      M.load xs d * (M.volume xs - M.load xs d) * M.cost xs r := by
  have overlap_eq : M.overlap xs (fun _ => 1) d = M.load xs d := by
    unfold overlap load pair Q S
    congr 1
    apply List.map_congr_left
    intro x hx
    have k := ((M.active xs x).mp hx).1
    rcases binary x k with e|e <;> simp [sq,e]
  have k := M.joint_limit h (fun _ => 1) d
  rw [unit_load,unit_signed,cancel,Int.mul_zero,Int.mul_zero,Int.sub_zero,overlap_eq,
    show sq 0 = 0 by decide,Int.sub_zero,product_sq] at k
  have diff (a b : Int) : a*b - sq b = b*(a-b) := by
    rw [Int.mul_sub,Int.mul_comm b a,sq]
  rw [diff,sq,Int.mul_assoc,Int.mul_left_comm _ (M.volume xs) (M.cost xs r)] at k
  apply Int.le_of_mul_le_mul_left _ p
  exact k

end Table

/-! ## One operation shared by two repair duties

The middle contact earns credit in both counts. All six directional
masses are positive. Treating the loads as disjoint demands a scaled
cost of 72 when the actual cost is 48. The overlap correction is exact.
-/
namespace Shared
def channels : List Nat := [0,1,2]
def work : Table Nat :=
  ⟨fun i => if i = 1 then 6 else 5,fun i => if i = 1 then 2 else 3⟩
def rate (i : Nat) : Int := if i = 1 then 2 else 1
def left (i : Nat) : Int := if i = 2 then 0 else 1
def right (i : Nat) : Int := if i = 0 then 0 else 1

theorem shared_exact : work.Exact channels 4 rate := by
  refine ⟨by decide,?_⟩
  intro i _
  by_cases h : i = 1 <;> simp [work,Table.gross,Table.flow,rate,h]

theorem strict_overlap :
    let A := work.load channels left
    let B := work.load channels right
    let O := work.overlap channels left right
    let I := 4 * work.signed channels left
    let J := 4 * work.signed channels right
    let C := work.cost channels rate
    A = 16 ∧ B = 16 ∧ O = 8 ∧ I = 24 ∧ J = 24 ∧ C = 48 ∧
      A*(B*C) < B*sq I + A*sq J ∧
      sq (A*J - O*I) = (A*B - sq O)*(A*C - sq I) := by
  decide

end Shared

/-! ## Two equal reader pools

For a target with two positive and two negative candidate readers,
the ordered reader counts are 2, 2, 8 for positive agreement, negative
agreement and disagreement. Give fresh and spent cells weights 9 and 1.
With equal weights for the two target states, the unlabelled forward
and reverse masses are both 28. Keeping the three channels gives the
strictly positive unscaled cost 640/25, attained by the signed contrast.
-/
namespace Readers

def tags : List Nat := [0,1,2]
def sample : Table Nat := ⟨fun i => if i = 0 then 18 else if i = 1 then 2 else 8,
  fun i => if i = 0 then 2 else if i = 1 then 18 else 8⟩
def contrast (i : Nat) : Int := if i = 0 then 1 else if i = 1 then -1 else 0
def skew (i : Nat) := 4*contrast i

theorem reader_exact : sample.Exact tags 5 skew := by
  refine ⟨by decide,?_⟩
  intro i hi
  simp [tags] at hi
  rcases hi with rfl|rfl|rfl <;> decide

theorem positive_hidden :
    sample.net tags = 0 ∧ sample.volume tags = 56 ∧
    sample.signed tags contrast = 32 ∧ sample.load tags contrast = 40 ∧
    sample.cost tags skew = 640 ∧
    sq (5*sample.signed tags contrast) = sample.load tags contrast * sample.cost tags skew := by
  decide

end Readers
end Traffic
