module

public import Mathlib.Algebra.Group.Basic

@[expose] public section

/-!
# Refocusing two marks by their sum

Use a rotation v and an arm control r reversing it. The marks
drive the first echo by r or r^2. At half strength they drive the
second echo by a half turn or r. The half-strength operation at
sum one cancels regardless of its value.

Products act rightmost first. Each equality holds on a full
reversible operator, so the input need never be initialized.
-/

namespace Distinctions.Observer.EncounterLoan

variable {G : Type*} [Group G]

def echo (a v : G) := a * v * a⁻¹ * v

def block (r h v : G) (x y : Bool) :=
  let s := x.toNat + y.toNat
  let a := r^s
  let l := if s = 1 then h else if s = 2 then r else 1
  echo l (echo a v)

def loop (a b : G) := a * b * a⁻¹ * b⁻¹

theorem cancel (r v : G) (hr : r*v = v⁻¹*r) : echo r v = 1 := by
  rw [echo,hr,mul_assoc _ r r⁻¹,mul_inv_cancel,mul_one,inv_mul_cancel]

theorem reverse_more (r v : G) (hr : r*v = v⁻¹*r) :
    r^2 * v = v * r^2 ∧ r * (v*v) = (v*v)⁻¹ * r := by
  have hi : r * v⁻¹ = v * r := by
    calc
      _ = (v*(r*v))*v⁻¹ := by rw [hr,← mul_assoc v, mul_inv_cancel,one_mul]
      _ = _ := by rw [← mul_assoc v r,mul_assoc,mul_inv_cancel,mul_one]
  constructor
  · rw [sq,mul_assoc,hr,← mul_assoc,hi,mul_assoc]
  · rw [← mul_assoc,hr,mul_assoc,hr,mul_inv_rev,← mul_assoc]

theorem refocus (r h v : G) (hr : r*v = v⁻¹*r) (x y : Bool) :
    block r h v x y = if x || y then 1 else v^4 := by
  have he (a : G) : echo a 1 = 1 := by simp [echo]
  have hz (a : G) : echo 1 a = a*a := by simp [echo]
  cases x <;> cases y
  · change echo 1 (echo (r^0) v) = v^4
    rw [pow_zero,hz,hz,pow_succ,pow_succ,sq,mul_assoc (v*v)]
  · change echo h (echo (r^1) v) = 1
    rw [pow_one,cancel r v hr,he]
  · change echo h (echo (r^1) v) = 1
    rw [pow_one,cancel r v hr,he]
  · change echo r (echo (r^2) v) = 1
    obtain ⟨ha,hb⟩ := reverse_more r v hr
    rw [show echo (r^2) v = v*v by rw [echo,ha,mul_assoc v,mul_inv_cancel,mul_one]]
    exact cancel r (v*v) hb

theorem scalar_loop (x z k : G) (h : x*z = k*(z*x)) : loop x z = k := by
  rw [loop,h,mul_assoc _ _ x⁻¹,mul_assoc z,mul_inv_cancel,mul_one,
      mul_assoc,mul_inv_cancel,mul_one]

/-- The mark sum acts only in block. The parity bit acts only
in the second input to the commutator. -/
theorem sign (r h v z k : G) (hr : r*v = v⁻¹*r) (hk : v^4 * z = k * (z * v^4))
    (x y q : Bool) :
    loop (block r h v x y) (if q then z else 1) =
      if q && !(x || y) then k else 1 := by
  rw [refocus r h v hr]
  by_cases hs : (x || y) = true
  · simp [hs,loop]
  rw [Bool.eq_false_iff.mpr hs]
  cases q
  · simp [loop]
  · exact scalar_loop _ _ _ hk

end Distinctions.Observer.EncounterLoan
