module

public import Distinctions.Observer.RefillOverlap

@[expose] public section

/-!
# Compression of a transposition

Exchanging the two ports preserves exactly one of the three
complementary pairs of words. The other two pairs trade places.
The two port signs give a compressed form equal to two thirds of
this transposition minus one third of the identity.
-/

noncomputable section
namespace Distinctions.Observer.Refill

open Finset

def turn (k t : Slot) : Slot := ⟨(6 - k.val - t.val) % 3, Nat.mod_lt _ (by decide)⟩

def trans (i j a : Port) : Port := if a = i then j else if a = j then i else a

/-- Use equality of the two occupation bits to label a complementary
pair of words independently of its representative. -/
theorem pair_action {i j : Port} {k : Slot} (h : i ≠ j)
    (hk : ∀ l, inside i l = inside j l ↔ l = k) (t : Slot) (a : Port) :
    inside 0 (turn k t) = inside a (turn k t) ↔
      inside (trans i j 0) t = inside (trans i j a) t :=
  (by decide : ∀ i j : Port, ∀ k : Slot, i ≠ j →
    (∀ l, inside i l = inside j l ↔ l = k) → ∀ t a,
      inside 0 (turn k t) = inside a (turn k t) ↔
      inside (trans i j 0) t = inside (trans i j a) t) i j k h hk t a

private theorem coordinate (k t : Slot) {y : Vec} (hy : Plane y) :
    y (turn k t) = (if t = k then 3 * y k else 0) - y k - y t := by
  have eq : y 0 + (y 1 + y ⟨2,by decide⟩) = 0 := by simpa [Plane,Fin.sum_univ_succ] using hy
  fin_cases k <;> fin_cases t <;> norm_num [turn] <;> first | ring1 | linear_combination eq

theorem compressed (k : Slot) {x y : Vec} (hx : Plane x) (hy : Plane y) :
    star x ⬝ᵥ (fun t => y (turn k t)) = 3 * star (x k) * y k - star x ⬝ᵥ y := by
  have hz : ∑ t, star (x t) = 0 := by
    rw [← star_sum,show ∑ t, x t = 0 from hx,star_zero]
  simp only [dotProduct,Pi.star_apply,coordinate k _ hy,mul_sub,sum_sub_distrib,
    mul_ite,mul_zero,← sum_mul,hz,zero_mul,sub_zero]
  simp
  ring

theorem swap_formula {i j : Port} (h : i ≠ j) :
    ∃ k : Slot, (∀ l, inside i l = inside j l ↔ l = k) ∧
      ∀ x y, Plane x → Plane y → star (emit i x) ⬝ᵥ emit j y =
        (2 * (star x ⬝ᵥ (fun t => y (turn k t))) - star x ⬝ᵥ y)/3 := by
  obtain ⟨k,hk⟩ := coincide h
  refine ⟨k,hk,?_⟩
  intro x y hx hy
  have g (l : Slot) : star (emit i x l) * emit j y l =
      (if l = k then 2 * star (x l) * y l else 0) - star (x l) * y l := by
    simp only [← hk l,emit,star_mul,star_sign]
    unfold sign
    cases inside i l <;> cases inside j l <;> simp <;> ring
  rw [compressed _ hx hy]
  simp only [dotProduct,Pi.star_apply,g,sum_sub_distrib]
  simp
  ring

end Distinctions.Observer.Refill
