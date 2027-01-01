module

public import VacancyOrbit

@[expose] public section

/-!
# A finite local surface certificate from the physical board

The old ring has cells 0,...,n−1. Both colors use the same lift.
An outer margin of one bounds all neighbors, including inverse edges.
The finite certificate below works for either sign of the base shift.
-/
namespace Vacancy

def mag (a : Int) := if a < 0 then -a else a
def span (s R : Int) := (R+1)*(mag s+2)
def slope (n s r i : Int) := if n-r ≤ i then s+1 else s
def lift (n i b u v : Int) := (i + u + b*v)%n

abbrev Box (R u v : Int) := -R ≤ u ∧ u ≤ R ∧ -R ≤ v ∧ v ≤ R

/-- Both sides of the ring cut and the suffix seam lie outside the
chosen interval of projected cells. -/
structure Chart (n s r i R : Int) : Prop where
  size : 3 ≤ n
  part : Part n r
  radius : 0 ≤ R
  width : 2*R+4 ≤ mag s
  left : span s R < i
  right : i + span s R < n
  seam : i + span s R < n-r ∨ n-r < i - span s R

/-- The two permanent ports and the mobile port, with exclusion at 0. -/
def Link (n : Int) (f : Board) (p q : Int) :=
  q=p ∨ q=(p+1)%n ∨ (p≠0 ∧ q=f p)

theorem signed (s : Int) : -mag s ≤ s ∧ s ≤ mag s := by
  unfold mag
  split <;> omega

theorem product_bound {a b x y : Int} (u : -a≤x ∧ x≤a) (v : -b≤y ∧ y≤b) :
    -(a*b) ≤ x*y ∧ x*y ≤ a*b := by
  have h : 0≤b := by omega
  have c := Int.mul_le_mul_of_nonneg_left v.2 (show 0≤a by omega)
  have d := Int.mul_le_mul_of_nonneg_left v.1 (show 0≤a by omega)
  rw [Int.mul_neg] at d
  by_cases e : 0≤y
  · have l := Int.mul_le_mul_of_nonneg_right u.1 e
    have r := Int.mul_le_mul_of_nonneg_right u.2 e
    rw [Int.neg_mul] at l
    omega
  · have l := Int.mul_le_mul_of_nonneg_right u.1 (show 0≤ -y by omega)
    have r := Int.mul_le_mul_of_nonneg_right u.2 (show 0≤ -y by omega)
    simp only [Int.mul_neg,Int.neg_mul,Int.neg_neg] at l r
    omega

theorem large_product {b t m : Int} (w : m < b ∨ b < -m) (m0 : 0 ≤ m)
    (z : t≠0) : m < b*t ∨ b*t < -m := by
  rcases w with h|h
  · by_cases p : 1 ≤ t
    · have q := Int.mul_le_mul_of_nonneg_left p (show 0≤b by omega)
      rw [Int.mul_one] at q
      omega
    · have q := Int.mul_le_mul_of_nonneg_left (show 1≤ -t by omega) (show 0≤b by omega)
      rw [Int.mul_one,Int.mul_neg] at q
      omega
  · by_cases p : 1 ≤ t
    · have q := Int.mul_le_mul_of_nonneg_left p (show 0≤ -b by omega)
      rw [Int.mul_one,Int.neg_mul] at q
      omega
    · have q := Int.mul_le_mul_of_nonneg_left (show 1≤ -t by omega) (show 0≤ -b by omega)
      rw [Int.mul_one,Int.mul_neg,Int.neg_mul] at q
      omega

namespace Chart
variable {n s r i R : Int} (C : Chart n s r i R)
include C

theorem steep : 2*(R+1) < slope n s r i ∨ slope n s r i < -(2*(R+1)) := by
  have h := C.width
  unfold mag at h
  unfold slope
  split <;> split at h <;> omega

omit C in
theorem margin {u v : Int} (p : Box (R+1) u v) :
    -span s R ≤ u + slope n s r i*v ∧ u + slope n s r i*v ≤ span s R := by
  have a : -(mag s+1) ≤ slope n s r i ∧ slope n s r i ≤ mag s+1 := by
    have := signed s
    unfold slope
    split <;> omega
  have b := product_bound p.2.2 a
  rw [Int.mul_comm v] at b
  unfold span
  rw [Int.mul_add,Int.mul_one] at b
  rw [Int.mul_add]
  omega

theorem region {u v : Int} (p : Box (R+1) u v) :
    let j := i+u+slope n s r i*v
    0<j ∧ j<n ∧ (n-r≤j ↔ n-r≤i) := by
  have a := margin (n:=n) (s:=s) (r:=r) (i:=i) p
  have b := C.left
  have c := C.right
  have d := C.seam
  dsimp only
  omega

theorem line {u v : Int} (p : Box (R+1) u v) :
    lift n i (slope n s r i) u v = i+u+slope n s r i*v := by
  have a := C.region p
  exact Int.emod_eq_of_lt (by omega) a.2.1

theorem injective {u v x y : Int} (p : Box (R+1) u v) (q : Box (R+1) x y)
    (eq : lift n i (slope n s r i) u v = lift n i (slope n s r i) x y) :
    u=x ∧ v=y := by
  rw [C.line p,C.line q] at eq
  have m := C.radius
  by_cases h : v=y
  · subst v; omega
  · have t := large_product C.steep (by omega) (show v-y ≠ 0 by omega)
    rw [Int.mul_sub] at t
    omega


theorem real {u v : Int} (p : Box (R+1) u v) :
    let j := lift n i (slope n s r i) u v
    0<j ∧ j<n ∧ (n-r≤j ↔ n-r≤i) := by
  rw [C.line p]
  exact C.region p

theorem horizontal {u v : Int} (p : Box (R+1) u v) (q : Box (R+1) (u+1) v) :
    (lift n i (slope n s r i) u v + 1)%n =
    lift n i (slope n s r i) (u+1) v := by
  rw [C.line p,C.line q,show i+u+slope n s r i*v+1=i+(u+1)+slope n s r i*v by omega]
  have h := C.region q
  exact Int.emod_eq_of_lt (by omega) h.2.1

theorem mobile {u v : Int} (p : Box (R+1) u v) :
    board n s r (lift n i (slope n s r i) u v) =
    lift n i (slope n s r i) u (v+1) := by
  have h := C.real p
  rw [simple (s:=s) (r:=r) ⟨by omega,h.2.1⟩]
  unfold height
  rw [ite_eq_right (show lift n i (slope n s r i) u v ≠ 0 by omega),C.line p]
  have g := C.region p
  conv => rhs; unfold lift
  rw [Int.mul_add,Int.mul_one]
  congr 1
  unfold slope at *
  repeat' first | omega | split

theorem outbound {u v : Int} (p : Box R u v) (j : Int) :
    Link n (board n s r) (lift n i (slope n s r i) u v) j ↔
    j=lift n i (slope n s r i) u v ∨
    j=lift n i (slope n s r i) (u+1) v ∨
    j=lift n i (slope n s r i) u (v+1) := by
  have a : Box (R+1) u v := by unfold Box; omega
  have b : Box (R+1) (u+1) v := by unfold Box; omega
  have h := C.real a
  have f : lift n i (slope n s r i) u v ≠ 0 := by omega
  rw [Link,C.horizontal a b,C.mobile a,and_iff_right f]

theorem inbound {u v : Int} (p : Box R u v) {j : Int} (hj : Slot n j) :
    Link n (board n s r) j (lift n i (slope n s r i) u v) ↔
    j=lift n i (slope n s r i) u v ∨
    j=lift n i (slope n s r i) (u-1) v ∨
    j=lift n i (slope n s r i) u (v-1) := by
  have a : Box (R+1) u v := by unfold Box; omega
  have b : Box (R+1) (u-1) v := by unfold Box; omega
  have c : Box (R+1) u (v-1) := by unfold Box; omega
  have d := C.horizontal b (by rw [Int.sub_add_cancel]; exact a)
  rw [Int.sub_add_cancel] at d
  have e := C.mobile c
  rw [Int.sub_add_cancel] at e
  have t := C.real b
  have z := C.real c
  unfold Link
  constructor
  · rintro (h|h|⟨_,h⟩)
    · exact .inl h.symm
    · have k := small (h.symm.trans d.symm) (by omega) (by omega)
      exact .inr (.inl (by omega))
    · exact .inr (.inr ((full C.size C.part s).2.1 j _ hj ⟨by omega,z.2.1⟩
        (h.symm.trans e.symm)))
  · rintro (rfl|rfl|rfl)
    · exact .inl rfl
    · exact .inr (.inl d.symm)
    · exact .inr (.inr ⟨by omega,e.symm⟩)

end Chart
end Vacancy
