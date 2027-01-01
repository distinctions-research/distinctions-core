module

public import ConeSelect

@[expose] public section

/-!
# A scalar test and its finite-resolution version

For the algebraic result we need only a few laws valid in the real
numbers. Writing a = J+h and b+h = J avoids subtraction in the
interface. No positivity or choice of phase is needed.
-/
namespace Cone

structure Scalar (R : Type) [Zero R] [Add R] [Mul R] : Prop where
  zeroAdd : ∀ x : R, 0+x=x
  commute : ∀ x y : R, x+y=y+x
  associate : ∀ x y z : R, (x+y)+z=x+(y+z)
  cancel : ∀ {x y z : R}, x+y=x+z → y=z
  twice : ∀ {x : R}, x+x=0 → x=0
  swap : ∀ x y : R, x*y=y*x
  distribute : ∀ x y z : R, x*(y+z)=x*y+x*z
  zeroProduct : ∀ {x y : R}, x*y=0 ↔ x=0 ∨ y=0

namespace Scalar
variable {R : Type} [Zero R] [Add R] [Mul R] (s : Scalar R)
include s

theorem doubled (x : R) : x+x=0 ↔ x=0 :=
  ⟨s.twice,fun h => by rw [h,s.zeroAdd]⟩

theorem difference (J h a b : R) (plus : a = J+h) (minus : b+h=J) :
    a*a=b*b ↔ J*h=0 := by
  have diff : a = b+(h+h) := by rw [plus,← minus,s.associate]
  have sum : a+b = J+J := by rw [plus,s.associate,s.commute h b,minus]
  have eq : a*a = b*b ↔ (a+b)*a = (a+b)*b := by
    rw [s.swap (a+b),s.swap (a+b),s.distribute,s.distribute,s.swap b a,s.commute (a*a)]
    exact ⟨fun p => by rw [p], s.cancel⟩
  rw [eq,diff,s.distribute _ b (h+h),s.commute (_*b)]
  have k : b+(h+h)+b = J+J := by rw [← diff,sum]
  rw [k]
  have cancelRight (x y : R) : x+y=y ↔ x=0 := by
    rw [s.commute x y]
    exact ⟨fun p => s.cancel (p.trans ((s.commute y 0).trans (s.zeroAdd y)).symm),
      fun h => by rw [h,s.commute,s.zeroAdd]⟩
  rw [cancelRight,s.zeroProduct,s.doubled,s.doubled,s.zeroProduct]

theorem selection (J h a b : R) (plus : a=J+h) (minus : b+h=J) :
    a*a=b*b ∧ a≠0 ∧ h≠0 ↔ J=0 ∧ h≠0 := by
  rw [s.difference J h a b plus minus,s.zeroProduct]
  constructor
  · exact fun p => ⟨p.1.resolve_right p.2.2,p.2.2⟩
  · rintro ⟨p,q⟩
    exact ⟨.inl p,by rw [plus,p,s.zeroAdd]; exact q,q⟩

end Scalar

theorem intModel : Scalar Int :=
  ⟨Int.zero_add,Int.add_comm,Int.add_assoc,fun h => by omega,
   fun h => by omega,Int.mul_comm,Int.mul_add,Int.mul_eq_zero⟩

/-- Distance between doubled characteristic speeds. -/
def gap (J h : Int) := (↑(speed (J+h)) - ↑(speed (J-h)) : Int).natAbs

theorem exact_gap (J h : Int) :
    gap J h = 6*min J.natAbs h.natAbs := by
  unfold gap speed
  rw [Nat.min_def]
  split <;> omega

theorem resolution (J h : Int) (tol : Nat) :
    gap J h ≤ tol ↔ 6*J.natAbs ≤ tol ∨ 6*h.natAbs ≤ tol := by
  rw [exact_gap,Nat.min_def]
  split <;> omega

/-- A lower bound on the creation channel makes the test informative
    about exchange. Mere nonzero creation would be insufficient. -/
theorem robust (J h : Int) (tol : Nat) (detected : tol < 6*h.natAbs)
    (close : gap J h ≤ tol) : 6*J.natAbs ≤ tol :=
  ((resolution J h tol).mp close).resolve_right (Nat.not_le_of_lt detected)

theorem sharp (tol : Nat) :
    ∃ J h, creates J h ∧ 6*J.natAbs ≤ tol ∧ tol < 6*h.natAbs ∧
      gap J h = 6*(tol/6) ∧ J.natAbs = tol/6 := by
  refine ⟨(tol/6 : Nat), (tol+1 : Nat), ?_⟩
  rw [exact_gap]
  simp [creates,edge,Nat.min_def]
  split <;> omega

end Cone
