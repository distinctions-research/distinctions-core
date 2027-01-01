module

public import Distinctions.Observer.FormationConfidence

@[expose] public section

/-!
# Two material tests for a three-level resource

The first test keeps only the antisymmetric pair of triplets. The
second also keeps both mixed spin sectors. Their partial transposes
stay between minus the identity and twice the identity. We prove
this by isolating the rank-one direction of the vectorized triplet.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange

open Matrix SeparatedRead
open scoped ComplexOrder

namespace Corners

def Q : Op := (4:ℂ)⁻¹ • both

def T := ray triplet

private theorem flip (i j : Arm) : triplet (i.swap,j) = triplet (i,j) := by
  simp only [triplet,Prod.swap_eq_iff_eq_swap,Prod.swap_swap]
  rw [add_comm]

private theorem swap (i j : Arm) : triplet (j,i) = triplet (i,j) := by
  have h : j = i.swap ↔ i = j.swap := by
    rw [← Prod.swap_eq_iff_eq_swap,eq_comm]
  simp only [triplet,h,eq_comm (a := j) (b := i)]

private theorem real (v : Index) : star (triplet v) = triplet v := by
  unfold triplet
  split_ifs <;> simp

private theorem entry (V : Op) (i j : Arm) (w : Index) :
    (Q*V) (i,j) w = (4:ℂ)⁻¹ *
      (V (i,j) w + V (i,j.swap) w + (V (i.swap,j) w + V (i.swap,j.swap) w)) := by
  rw [Q,both,smul_mul_assoc,mul_assoc,add_mul,one_mul,smul_apply,add_apply,A,left]
  simp only [add_mul,one_mul,add_apply,B,left,smul_eq_mul]

private theorem pair (i j k l : Arm) :
    Q (i,j) (k,l) = triplet (i,k) * triplet (j,l) := by
  have h := entry 1 i j (k,l)
  rw [mul_one] at h
  rw [h]
  have ht (a b : Arm) : (1 : Op) (a,b) (k,l) =
      (if a = k then 1 else 0) * (if b = l then 1 else 0) := by
    by_cases h₀ : a = k <;> by_cases h₁ : b = l <;> simp [Matrix.one_apply,h₀,h₁]
  simp only [ht,triplet,Prod.swap_eq_iff_eq_swap]
  ring

theorem unchanged : pt Q = Q := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change Q (i,l) (k,j) = _
  rw [pair,pair,swap j l]

theorem to_ray : pt (Q*W) = T := by
  have hw : Q*W = W*Q := by rw [Q,smul_mul_assoc,mul_smul_comm,Wboth]
  rw [hw]
  ext ⟨i,j⟩ ⟨k,l⟩
  change (W*Q) (i,l) (k,j) = triplet (i,j) * star (triplet (k,l))
  rw [W,left,real]
  change Q (l,i) (k,j) = _
  rw [pair,swap k l,mul_comm]

theorem conclusive : pt R = (2:ℂ)⁻¹ • (Q - T) := by
  have h : R = (2:ℂ)⁻¹ • (Q-Q*W) := by
    rw [R,Q,mul_sub,mul_one,smul_mul_assoc]
    module
  rw [h]
  change (2:ℂ)⁻¹ • (pt Q - pt (Q*W)) = _
  rw [unchanged,to_ray]

theorem adjQ : Qᴴ = Q := by
  simp only [Q,both,conjTranspose_smul,star_inv₀,star_ofNat,conjTranspose_mul,
    conjTranspose_add,conjTranspose_one,adjA,adjB]
  simp only [add_mul,one_mul,mul_add,mul_one,AB]
  congr 1
  abel

theorem QQ : Q * Q = Q := by
  have hb : both*both = both + both + (both+both) := by
    conv_lhs => rhs; rw [both]
    simp only [← mul_assoc,mul_add,mul_one,bothA,add_mul,bothB]
  rw [Q,smul_mul_assoc,mul_smul_comm,hb]
  module

theorem QT : Q * T = T := by
  have h (i j : Arm) : triplet (i,j.swap) = triplet (i,j) := by
    rw [swap j.swap i,flip,swap i j]
  ext ⟨i,j⟩ p
  rw [entry]
  simp only [T,ray,of_apply,flip,h]
  ring

theorem adjT : Tᴴ = T := by
  ext i j
  simp [T,ray,real,mul_comm]

theorem TT : T * T = (3:ℂ) • T := by
  ext i j
  have h := triplet_norm
  simp only [dotProduct,Pi.star_apply] at h
  simp only [T,ray,mul_apply,of_apply,smul_apply,smul_eq_mul]
  rw [← h,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem one_only : oneSinglet = (2:ℂ)⁻¹ • (1 - A*B) := by
  simp only [oneSinglet,add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one]
  module

theorem unchanged_mixed : pt oneSinglet = oneSinglet := by
  have h : pt (A*B) = A*B := by
    ext ⟨i,j⟩ ⟨k,l⟩
    change (A*B) (i,l) (k,j) = _
    rw [A,left,left]
    have he : j = l.swap ↔ l = j.swap := by
      rw [← Prod.swap_eq_iff_eq_swap,eq_comm]
    simp only [B,pull,of_apply,Prod.mk.injEq,he]
  have h₁ : pt (1 : Op) = 1 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [pt,Matrix.one_apply,eq_comm]
  rw [one_only]
  change (2:ℂ)⁻¹ • (pt (1 : Op) - pt (A*B)) = _
  rw [h₁,h]

private theorem pos {P : Op} (h : Pᴴ = P) (h' : P*P = P) :
    P.PosSemidef ∧ (1-P).PosSemidef := by
  constructor
  · simpa only [h,h'] using posSemidef_conjTranspose_mul_self P
  · have he : (1-P)ᴴ * (1-P) = 1-P := by
      rw [conjTranspose_sub,conjTranspose_one,h,sub_mul,one_mul,mul_sub,mul_one,h',
        sub_self,sub_zero]
    rw [← he]
    exact posSemidef_conjTranspose_mul_self _

private theorem half {P : Op} (h : P.PosSemidef) :
    ((2:ℂ)⁻¹ • P).PosSemidef := by
  have hp := h.conjTranspose_mul_mul_same ((2:ℂ)⁻¹ • (1 : Op))
  rw [conjTranspose_smul,star_inv₀,star_ofNat,conjTranspose_one,smul_mul_assoc,one_mul,
    mul_smul_comm,mul_one] at hp
  convert hp.add hp using 1
  module

theorem gap : (Q - (3:ℂ)⁻¹ • T).PosSemidef := by
  have ha : T*Q = T := by
    have h := congrArg Matrix.conjTranspose QT
    simpa only [conjTranspose_mul,adjQ,adjT] using h
  apply (pos ?_ ?_).1
  · simp only [conjTranspose_sub,conjTranspose_smul,star_inv₀,star_ofNat,adjQ,adjT]
  · simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,QQ,QT,ha,TT]
    module

theorem mixed_ok : oneSinglet.PosSemidef ∧ (1-oneSinglet).PosSemidef := by
  have h : (A*B)*(A*B) = 1 := by
    rw [← mul_assoc,mul_assoc A B A,AB,← mul_assoc,AA,one_mul,BB]
  apply pos
  · rw [one_only,conjTranspose_smul,star_inv₀,star_ofNat,conjTranspose_sub,
      conjTranspose_one,conjTranspose_mul,adjA,adjB,AB]
  · rw [one_only,smul_mul_assoc,mul_smul_comm,sub_mul,one_mul,mul_sub,mul_one,h]
    module

theorem bounds : (1 + pt R).PosSemidef ∧ (1 - pt R).PosSemidef := by
  rw [conclusive]
  obtain ⟨hp,hn⟩ := pos adjQ QQ
  constructor
  · convert hn.add (gap.add (half gap)) using 1
    module
  · have ht : T.PosSemidef := by
      have ht : ((3:ℂ)⁻¹ • T).PosSemidef := by
        apply (pos ?_ ?_).1
        · rw [conjTranspose_smul,star_inv₀,star_ofNat,adjT]
        · rw [smul_mul_assoc,mul_smul_comm,TT]
          module
      convert ht.add (ht.add ht) using 1
      module
    convert hn.add (half (hp.add ht)) using 1
    module

theorem enlarged : 1-excluded = R+oneSinglet := by
  rw [excluded,split]
  module

theorem enlarged_bounds : (1 + pt (1-excluded)).PosSemidef ∧
    (1+1 - pt (1-excluded)).PosSemidef := by
  have ht : pt (1-excluded) = pt R + oneSinglet := by
    rw [enlarged]
    change pt R + pt oneSinglet = _
    rw [unchanged_mixed]
  rw [ht]
  constructor
  · convert bounds.1.add mixed_ok.1 using 1
    abel
  · convert bounds.2.add mixed_ok.2 using 1
    abel

theorem enlarged_mass : mass (1-excluded) = 9 ∧ singleMass (1-excluded) = 6 := by
  rw [mass,singleMass,Matrix.sub_mul,Matrix.one_mul,excluded_zero,sub_zero,
    trace_sub,tr_one,tr_F,excluded,trace_sub,trace_add,tr_one,tr_R,trace_smul,tr_F]
  norm_num

end Corners

open Corners

/-- The conclusive test and the test retaining all one-parent cases
meet the required transposed bounds on the material system. -/
theorem corners_three : ∃ E G : Op,
    (E.PosSemidef ∧ (1-E).PosSemidef ∧ (1 + pt E).PosSemidef ∧
      (1+1 - pt E).PosSemidef ∧ mass E = 3 ∧ singleMass E = 3) ∧
    (G.PosSemidef ∧ (1-G).PosSemidef ∧ (1 + pt G).PosSemidef ∧
      (1+1 - pt G).PosSemidef ∧ mass G = 9 ∧ singleMass G = 6) := by
  obtain ⟨he,he'⟩ := Corners.pos adjR projection
  obtain ⟨hg,hg'⟩ := Corners.pos excluded_adjoint excluded_projector
  refine ⟨R,1-excluded,⟨he,he',bounds.1,?_,?_⟩,
    ⟨hg',?_,enlarged_bounds.1,enlarged_bounds.2,enlarged_mass⟩⟩
  · rw [add_sub_assoc]
    exact PosSemidef.one.add bounds.2
  · norm_num [mass,singleMass,odd,tr_R]
  · rwa [sub_sub_cancel]

end Distinctions.Observer.FormationExchange
