module

public import Distinctions.Observer.FormationExchangeSector

@[expose] public section

/-!
# The four incoming statuses at fixed outgoing binding

Project both outgoing arm labels onto their uniform modes. A difference
mode on input represents the unbound combination. At equal incident
flux the four output matrices add to the identity. The conclusive test
kills both even alternatives and accepts the two odd alternatives with
identical compressed matrices.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange

open Matrix

def contact : Bool → Bool → Op
  | false, false => S₀₀
  | false, true => S₀₁
  | true, false => S₁₀
  | true, true => S₁₁

/-- The first two arguments indicate whether each input mode is a
difference. The last two name the selected arms in the physical basis. -/
def mode (a b i j : Bool) : ℂ :=
  ((if a && i then -1 else 1) * (if b && j then -1 else 1) : ℂ) / 2

theorem orthogonal (a b c d : Bool) :
    ∑ i, ∑ j, star (mode a b i j) * mode c d i j = if (a,b) = (c,d) then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [mode,Fintype.sum_bool]

def arrival (a b : Bool) : Op :=
  ∑ i, ∑ j, (star (mode false false i j) * mode a b i j) • contact i j

theorem slices :
    arrival false false = mean ∧ arrival true false = X ∧
    arrival false true = Y ∧ arrival true true = mixed := by
  simp [arrival,mode,contact,Fintype.sum_bool,mean,X,Y,mixed]
  constructor
  · module
  refine ⟨?_,?_,?_⟩ <;> module

private theorem reverse (P Q : Op) (hp : Pᴴ = P) (hq : Qᴴ = Q) (hr : P*Q = W) :
    Q*P = W := by
  rw [← hq, ← hp, ← conjTranspose_mul,hr,adjW]

/-- Sum over incoming statuses after projecting the two outgoing
labels onto the uniform modes. -/
theorem total : F + (effect mean + effect mixed) = 1 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := transpositions
  have e₀ : S₀₀*S₀₀ = 1 := square _ (fun _ => rfl)
  have e₁ : S₀₁*S₀₁ = 1 := square _ (fun _ => rfl)
  have e₂ : S₁₀*S₁₀ = 1 := square _ (fun _ => rfl)
  have e₃ : S₁₁*S₁₁ = 1 := square _ (fun _ => rfl)
  have ha := reverse _ _ h₀ h₃ straight
  have hb : S₁₀*S₀₁ = A*B*W := by
    rw [← h₂,← h₁,← conjTranspose_mul,crossed,self_cross]
  rw [paired]
  simp only [effect,mean,mixed,conjTranspose_smul,star_inv₀,star_ofNat,
    conjTranspose_sub,conjTranspose_add,h₀,h₁,h₂,h₃,smul_mul_assoc,mul_smul_comm,
    sub_mul,mul_sub,add_mul,mul_add,e₀,e₁,e₂,e₃,ha,hb,straight,crossed]
  ext i j
  simp only [smul_apply,smul_eq_mul,add_apply,sub_apply]
  ring

theorem odd : R*F = R := by
  rw [paired,mul_sub,mul_smul_comm,mul_one,mul_smul_comm,mul_add,
    ← mul_assoc R, ← mul_assoc R,RA,RB,RW]
  module

private theorem cancel (P Q : Op) (hq : Q*Q = 1) (ht : R*(P*Q) = -R) :
    R*P = -(R*Q) := by
  have h := congrArg (fun d => d*Q) ht
  simpa only [mul_assoc,hq,mul_one,neg_mul] using h

/-- A hit excludes both previously bound and neither previously bound. -/
theorem even_zero : R*mean = 0 ∧ R*mixed = 0 := by
  have ha := cancel S₀₀ S₁₁ (square _ (fun _ => rfl)) (by rw [straight,RW])
  have hb := cancel S₀₁ S₁₀ (square _ (fun _ => rfl))
    (by rw [crossed,← mul_assoc R,← mul_assoc R,RA,RB,RW])
  simp only [mean,mixed,mul_smul_comm,mul_add,mul_sub,ha,hb]
  constructor <;> module

theorem swap_modes : W*X = Y*W := by
  have h₀ : W*S₀₀ = S₀₀*W := by
    ext i j
    rw [W,S₀₀,left,left]
    rfl
  have h₁ : W*S₀₁ = S₁₀*W := by
    ext i j
    rw [W,S₀₁,S₁₀,left,left]
    rfl
  have h₂ : W*S₁₀ = S₀₁*W := by
    ext i j
    rw [W,S₀₁,S₁₀,left,left]
    rfl
  have h₃ : W*S₁₁ = S₁₁*W := by
    ext i j
    rw [W,S₁₁,left,left]
    rfl
  simp only [X,Y,mul_smul_comm,smul_mul_assoc,mul_add,mul_sub,sub_mul,add_mul,h₀,h₁,h₂,h₃]
  congr 1
  abel

theorem symmetric_parents : R * effect X * R = R * effect Y * R := by
  have he : effect Y = W * effect X * W := by
    have h : Y = W*X*W := by rw [swap_modes,mul_assoc,WW,mul_one]
    rw [h,effect,effect,conjTranspose_mul,conjTranspose_mul,adjW]
    simp only [← mul_assoc]
    rw [mul_assoc (W*X) W W,WW,mul_one]
  have hr : W*R = -R := by
    have h := congrArg Matrix.conjTranspose RW
    simpa only [adjR,adjW,conjTranspose_neg,conjTranspose_mul] using h
  rw [he,← mul_assoc R,← mul_assoc R,RW,mul_assoc _ W R,hr,neg_mul,neg_mul,mul_neg,neg_neg]

theorem single : R * effect X * R = (2:ℂ)⁻¹ • R ∧
    R * effect Y * R = (2:ℂ)⁻¹ • R := by
  have h : R * F * R = R := by rw [odd,projection]
  rw [F,mul_add,add_mul,symmetric_parents] at h
  rw [symmetric_parents]
  suffices R * effect Y * R = (2:ℂ)⁻¹ • R from ⟨this,this⟩
  conv_rhs => rw [← h]
  module

end Distinctions.Observer.FormationExchange
