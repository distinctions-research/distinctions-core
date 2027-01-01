module

public import Distinctions.Observer.FirstHistory

@[expose] public section

/-!
# A shared order on nearby reset rays

A change of basis acts only on the second physical bit. Two singular
vectors from opposite write spaces are orthogonal in common coordinates.
They cannot both be close to the same corner if the corresponding basis
vectors still have overlap at least one half.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows

open Matrix FirstCorner Finset

/-- Express the second bit in a new basis, leaving the first unchanged. -/
def change (P : Mat) (X : Write) : Write :=
  Matrix.of fun i j => ∑ k, P i.2 k * X (i.1,k) j

def move (P : Mat) (x : Ket) : Ket :=
  fun i => ∑ k, P i.2 k * x (i.1,k)

theorem change_apply (P : Mat) (U : Write) (u : Bool → ℂ) :
    change P U *ᵥ u = move P (U *ᵥ u) := by
  funext i
  simp only [move,mulVec,dotProduct,change,of_apply,Finset.sum_mul,Finset.mul_sum,
    mul_assoc]
  exact sum_comm

theorem move_sub (P : Mat) (x y : Ket) :
    move P (x-y) = move P x - move P y := by
  funext i
  simp only [move,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem move_line (P : Mat) (a : Word) (z : ℂ) (i : Bool) :
    move P (line a z) (a.1,i) = P i a.2 * z := by
  obtain ⟨a,b⟩ := a
  simp [move,line,mul_ite]

theorem move_weight {P : Mat} (hp : P * Pᴴ = 1) (x : Ket) :
    weight (move P x) = weight x := by
  have hl : Pᴴ * P = 1 := mul_eq_one_comm.mp hp
  have hs (y : Bool → ℂ) : ∑ i, ‖(P *ᵥ y) i‖^2 = ∑ i, ‖y i‖^2 := by
    rw [← FirstDecision.norm_sum,← FirstDecision.norm_sum,star_mulVec,dotProduct_mulVec,
      vecMul_vecMul,hl,vecMul_one]
  simp only [weight,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => hs (fun j => x (i,j))

theorem move_close {P : Mat} {U : Write} {u : Bool → ℂ} {a : Word} {d : ℝ}
    (hp : P * Pᴴ = 1) (hn : Near d (U *ᵥ u) a) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      Real.sqrt (weight (change P U *ᵥ u - move P (line a z))) ≤ 4*d := by
  obtain ⟨z,hz,h⟩ := hn
  refine ⟨z,hz,?_⟩
  rwa [change_apply,← move_sub,move_weight hp]

theorem move_near {P : Mat} {U : Write} {u : Bool → ℂ} {a : Word} {d : ℝ}
    (hp : P * Pᴴ = 1) (hn : Near d (U *ᵥ u) a) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ i, ‖(change P U *ᵥ u) (a.1,i) - P i a.2 * z‖ ≤ 4*d := by
  obtain ⟨z,hz,h⟩ := move_close hp hn
  refine ⟨z,hz,fun i => ?_⟩
  rw [← move_line P a z i]
  refine le_trans (Real.le_sqrt_of_sq_le ?_) h
  exact single_le_sum (f := fun j => ‖(change P U *ᵥ u - move P (line a z)) j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ (a.1,i))

private theorem pairing (x y : Ket) :
    ‖star x ⬝ᵥ y‖ ≤ Real.sqrt (weight x) * Real.sqrt (weight y) := by
  have hx : 0 ≤ weight x := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul hx]
  apply Real.le_sqrt_of_sq_le
  simpa only [dotProduct,weight,Pi.star_apply,norm_star] using PartnerChange.cs (star x) y

private theorem line_weight {z : ℂ} (a : Word) (hz : ‖z‖ = 1) :
    weight (line a z) = 1 := by
  simp [line,weight,apply_ite norm,hz,ite_pow]

private theorem ideal {P : Mat} {a : Word} {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖star (line a z) ⬝ᵥ move P (line a w)‖ = ‖P a.2 a.2‖ := by
  have hi : star (line a z) ⬝ᵥ move P (line a w) = star z * (P a.2 a.2 * w) := by
    rw [← move_line P a w a.2]
    simp [dotProduct,line,ite_mul,apply_ite star]
  rw [hi,norm_mul,norm_star,hz,norm_mul,hw,mul_one,one_mul]

theorem disagree {P : Mat} {U V : Write} {u v : Bool → ℂ} {a : Word} {d : ℝ}
    (hp : P * Pᴴ = 1) (hc : 1/2 ≤ ‖P a.2 a.2‖) (hd : d ≤ 1/1000)
    (hu : Uᴴ * U = 1) (hn : star u ⬝ᵥ u = 1) (ho : Uᴴ * change P V = 0)
    (ha : Near d (U *ᵥ u) a) (hb : Near d (V *ᵥ v) a) : False := by
  obtain ⟨z,hz,h₁⟩ := ha
  obtain ⟨w,hw,h₂⟩ := move_close hp hb
  have h₀ : star (U *ᵥ u) ⬝ᵥ (change P V *ᵥ v) = 0 := by
    rw [star_mulVec,dotProduct_mulVec,vecMul_vecMul,ho]
    simp
  have h₃ := pairing (U *ᵥ u) (change P V *ᵥ v - move P (line a w))
  rw [dotProduct_sub,h₀,zero_sub,norm_neg,FirstCorner.length hu hn,
    Real.sqrt_one,one_mul] at h₃
  have h₄ := pairing (U *ᵥ u - line a z) (move P (line a w))
  rw [star_sub,sub_dotProduct,move_weight hp,line_weight a hw,Real.sqrt_one,mul_one] at h₄
  have h₅ := norm_sub_le (star (U *ᵥ u) ⬝ᵥ move P (line a w))
    (star (U *ᵥ u) ⬝ᵥ move P (line a w) - star (line a z) ⬝ᵥ move P (line a w))
  rw [sub_sub_cancel,ideal hz hw] at h₅
  linarith only [hc,hd,h₁,h₂,h₃,h₄,h₅]

end Distinctions.Observer.FirstRows
