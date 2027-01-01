module

public import Distinctions.Observer.MemorySwitch
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Calibrating the delivered letters

The mark identifies which of the two lagged source bits was consulted.
A payload error can corrupt the bit while leaving that mark intact.
The exact comparison and mark comparison have the same signed total
after averaging over endpoints.
-/

namespace Distinctions.Observer.MemorySwitch
open Finset Fintype

variable {n k : ℕ} {a b : Bool}

def delivered : Contact n k a b → Letter × Letter
  | .inl (.inl (u,v)) => (u.1,v.1)
  | .inl (.inr (u,_)) => (u.1,u.1)
  | .inr (u,_) => (u.1,u.1)

def sign (x : Bool) : ℤ := if x then 1 else -1

def measure (exactPayload : Bool) (u : Letter) : ℤ :=
  if exactPayload && u.2 then 0 else sign u.1

def calibration (n k : ℕ) := (k+4)*((n+1)^2-1)+n*(n+4)

theorem observed (f : Letter → ℤ) (n k : ℕ) (a b : Bool) :
    ∑ x : Contact n k a b, (f (delivered x).1 + f (delivered x).2) =
      (n+4 : ℤ) * ∑ u : Letter,
        ((settings n a u : ℤ) + settings n b u + 2)*f u +
      (k+4 : ℤ) * ∑ u : Letter,
        ((settings n a u : ℤ)+1)*((settings n b u : ℤ)+1)*(2*f u) := by
  rw [sum_sum_type,sum_sum_type,sum_prod_type,sum_prod_type,sum_prod_type]
  simp only [delivered, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, history_count]
  simp only [Fintype.sum_sigma,sum_const,card_univ,card_option,card_sum,Fintype.card_fin,card_prod,nsmul_eq_mul]
  push_cast
  simp only [mul_add, add_mul, sum_add_distrib, ← mul_sum]
  ring_nf
  simp only [← sum_mul]
  ring

theorem response (precise : Bool) (n k : ℕ) (a b : Bool) :
    ∑ x : Contact n k a b,
      (measure precise (delivered x).1 + measure precise (delivered x).2) =
      (calibration n k : ℤ)*(sign a+sign b) := by
  rw [observed]
  have hc : (calibration n k : ℤ) =
      ((k : ℤ)+4)*(((n : ℤ)+1)^2-1)+n*((n : ℤ)+4) := by
    unfold calibration
    have ht : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub ht]
    push_cast
    rfl
  rw [hc]
  cases precise <;> cases a <;> cases b <;>
    simp [Letter,sum_prod_type,sum_bool,measure,sign,settings] <;> first | ring1 | right; ring1

end Distinctions.Observer.MemorySwitch
