module

public import Distinctions.Observer.FormationExchange
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# The conclusive sector

A triplet is symmetric under the exchange of the two spins of one body.
The conclusive effect projects to two triplets and then keeps their
antisymmetric part under exchange of the bodies. The double singlet
contributes nothing because it is symmetric under that exchange.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange

open Matrix

theorem AA : A*A = 1 := square _ (fun _ => rfl)
theorem BB : B*B = 1 := square _ (fun _ => rfl)
theorem WW : W*W = 1 := square _ (fun _ => rfl)

theorem adjA : Aᴴ = A := hermitian _ (fun _ => rfl)
theorem adjB : Bᴴ = B := hermitian _ (fun _ => rfl)
theorem adjW : Wᴴ = W := hermitian _ (fun _ => rfl)

theorem AB : B*A = A*B := by
  ext i j
  rw [A,B,left,left]
  rfl

theorem WA : W*A = B*W := by
  ext i j
  rw [W,B,left,left]
  rfl

theorem WB : W*B = A*W := by
  ext i j
  rw [W,A,left,left]
  rfl

/-- Unnormalized projection onto both triplets. -/
def both : Op := (1+A)*(1+B)

def R : Op := (8:ℂ)⁻¹ • (both * (1-W))

theorem bothA : both*A = both := by
  have h : (1+B)*A = A*(1+B) := by rw [add_mul, AB, one_mul, mul_add,mul_one]
  have ha : (1+A)*A = 1+A := by rw [add_mul,one_mul,AA,add_comm]
  rw [both,mul_assoc,h,← mul_assoc,ha]

theorem bothB : both*B = both := by
  have h : (1+B)*B = 1+B := by rw [add_mul,one_mul,BB,add_comm]
  rw [both,mul_assoc,h]

theorem Wboth : W*both = both*W := by
  unfold both
  simp only [mul_add,add_mul,mul_one,one_mul,← mul_assoc,WA,WB]
  rw [mul_assoc B W B,WB,← mul_assoc B A W,AB]
  abel

theorem adjR : Rᴴ = R := by
  have h : bothᴴ = both := by
    simp only [both,conjTranspose_mul,conjTranspose_add,conjTranspose_one,adjA,adjB]
    simp only [add_mul,one_mul,mul_add,mul_one,AB]
    ac_rfl
  simp only [R,conjTranspose_smul,star_inv₀,star_ofNat,conjTranspose_mul,conjTranspose_sub,
    conjTranspose_one,h,adjW,sub_mul,one_mul,Wboth,mul_sub,mul_one]

theorem RA : R*A = R := by
  rw [R,smul_mul_assoc,mul_assoc,sub_mul,one_mul,WA,mul_sub,bothA,← mul_assoc,bothB,
    mul_sub,mul_one]

theorem RB : R*B = R := by
  rw [R,smul_mul_assoc,mul_assoc,sub_mul,one_mul,WB,mul_sub,bothB,← mul_assoc,bothA,
    mul_sub,mul_one]

theorem RW : R*W = -R := by
  rw [R,smul_mul_assoc,mul_assoc,sub_mul,one_mul,WW,← neg_sub 1 W,mul_neg,smul_neg]

theorem projection : R*R = R := by
  conv_lhs => rhs; rw [R,both]
  simp only [mul_smul_comm,← mul_assoc,mul_sub,mul_add,mul_one,add_mul,RA,RB,RW]
  module

private def sign (u : Arm) : ℂ :=
  if u = (false,true) then 1 else if u = (true,false) then -1 else 0

private def step (u v : Arm) : ℂ := if u = v then 1 else 0

private theorem wedge (u v : Arm) : step u v - step u.swap v = sign u * sign v := by
  rcases u with ⟨_|_,_|_⟩ <;> rcases v with ⟨_|_,_|_⟩ <;> norm_num [step,sign]

private theorem unit_entry (i j k l : Arm) :
    (1 : Op) (i,j) (k,l) = step i k * step j l := by
  by_cases hi : i = k <;> by_cases hj : j = l <;> simp [Matrix.one_apply,step,hi,hj]

private theorem double_entry (i j k l : Arm) :
    ((1-A)*(1-B)) (i,j) (k,l) = sign i * sign k * (sign j * sign l) := by
  rw [← wedge, ← wedge,sub_mul,one_mul, sub_apply, A, left]
  simp only [sub_apply,B,unit_entry]
  have h (a b : Arm) : pull (fun z => (z.1,z.2.swap)) (a,b) (k,l) =
      step a k * step b.swap l := by
    rw [← unit_entry]
    simp [pull,Matrix.one_apply,eq_comm]
  rw [h,h]
  ring

theorem singlet : W*((1-A)*(1-B)) = (1-A)*(1-B) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [W,left]
  change ((1-A)*(1-B)) (j,i) (k,l) = _
  rw [double_entry,double_entry]
  ring

/-- Exactly one body has a singlet. -/
def oneSinglet : Op := (4:ℂ)⁻¹ • ((1+A)*(1-B) + (1-A)*(1+B))

theorem split : F = R + (2:ℂ)⁻¹ • oneSinglet := by
  have h := singlet
  simp only [sub_mul,mul_sub,one_mul,mul_one,← mul_assoc,WA,WB] at h
  rw [paired,R,both,oneSinglet]
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_one,one_mul]
  have hz := congrArg (fun v => (8:ℂ)⁻¹ • v) h
  change (8:ℂ)⁻¹ • _ = (8:ℂ)⁻¹ • _ at hz
  rw [mul_assoc B W B,WB,← mul_assoc,AB] at hz
  symm at hz
  rw [← sub_eq_zero] at hz
  rw [← sub_eq_zero,← hz]
  module

end Distinctions.Observer.FormationExchange
