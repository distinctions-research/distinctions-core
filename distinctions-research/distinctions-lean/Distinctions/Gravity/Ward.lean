module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Polynomial identities over a commutative ring. Entries may be commuting
shift symbols. H denotes the trace reverse with both indices raised. -/
namespace Distinctions.Gravity
open Finset
variable {I R : Type} [Fintype I] [CommRing R]
def dot (q x : I → R) := ∑ i, q i * x i
def divT (q : I → R) (H : I → I → R) (j : I) := ∑ i, q i * H i j
def ein (q k : I → R) (g H : I → I → R) (i j : I) :=
  dot q k * H i j - k i * divT q H j - k j * divT q H i + g i j * dot q (divT q H)
def shift (q k : I → R) (g : I → I → R) (x : I → R) (i j : I) :=
  k i * x j + k j * x i - g i j * dot q x
def stress4 (q k : I → R) (g : I → I → R) (w : I → R) (i j : I) :=
  w i * w j - k i * k j + g i j * dot q k

variable (q k : I → R) (g : I → I → R) (hg : divT q g = k)
include hg in
theorem bianchi (H : I → I → R) : divT q (ein q k g H) = 0 := by
  funext j
  have h := congrFun hg j
  have e : divT q (ein q k g H) j =
        dot q k * divT q H j - dot q k * divT q H j -
        k j * dot q (divT q H) + divT q g j * dot q (divT q H) := by
    unfold ein divT dot
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    congr 2
    · congr 1
      · rw [Finset.mul_sum]; apply sum_congr rfl; intros; ring
      · rw [Finset.sum_mul]; apply sum_congr rfl; intros; ring
    · rw [Finset.mul_sum]; apply sum_congr rfl; intros; ring
    · rw [Finset.sum_mul]; apply sum_congr rfl; intros; ring
  rw [e,h,Pi.zero_apply]
  ring

include hg in
theorem divShift (x : I → R) (j : I) :
    divT q (shift q k g x) j = dot q k * x j := by
  have e : divT q (shift q k g x) j =
      dot q k * x j + k j * dot q x - divT q g j * dot q x := by
    simp only [divT,shift,dot,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_mul]; apply sum_congr rfl; intros; ring
      · rw [Finset.mul_sum]; apply sum_congr rfl; intros; ring
    · rw [Finset.sum_mul]; apply sum_congr rfl; intros; ring
  rw [e,congrFun hg j]; ring

include hg in
theorem gauge (x : I → R) : ein q k g (shift q k g x) = 0 := by
  have e : dot q (divT q (shift q k g x)) = dot q k * dot q x := by
    simp only [dot,divShift q k g hg]
    rw [Finset.mul_sum]; apply sum_congr rfl; intros; ring
  funext i j
  simp only [ein,e,divShift q k g hg,Pi.zero_apply]
  unfold shift
  ring

include hg in
theorem ward (w : I → R) (j : I) :
    divT q (stress4 q k g w) j = dot q w * w j := by
  have e : divT q (stress4 q k g w) j =
      dot q w * w j - dot q k * k j + divT q g j * dot q k := by
    simp only [divT,stress4,dot,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
    congr 1
    · congr 1 <;> rw [Finset.sum_mul] <;> apply sum_congr rfl <;> intros <;> ring
    · rw [Finset.sum_mul]; apply sum_congr rfl; intros; ring
  rw [e,congrFun hg j]; ring

end Distinctions.Gravity
