module

public import Distinctions.Forgetting.Transport

@[expose] public section

/-!
# Stochastic steps followed by conditional replacement

Equation (4) of The Laws of Forgetting. The loss at a stationary channel
is the conditional divergence of the old input given the new one. A
second nonnegative term is charged for replacing the new hidden state.
-/
noncomputable section
namespace Distinctions.FiniteProbInfo.Law
open Finset
variable {Ω Γ Y : Type*} [Fintype Ω] [Fintype Γ] [Fintype Y]
  (P Q : Law Ω) (T : Ω → Law Γ)

def joint : Law (Ω × Γ) where
  mass z := P.mass z.1 * (T z.1).mass z.2
  nonneg z := mul_nonneg (P.nonneg _) ((T _).nonneg _)
  total := by simp only [Fintype.sum_prod_type,← mul_sum,total,mul_one]

theorem joint_support (h : P.Supported Q) : (P.joint T).Supported (Q.joint T) := by
  rintro ⟨x,y⟩ hx
  have hh : 0 < P.mass x * (T x).mass y := hx
  exact mul_pos (h x (pos_of_mul_pos_left hh ((T x).nonneg y)))
    (pos_of_mul_pos_right hh (P.nonneg x))

theorem joint_kl (h : P.Supported Q) :
    (P.joint T).kl (Q.joint T) (P.joint_support Q T h) = P.kl Q h := by
  rw [kl,kl,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ y, (T x).mass y * (P.mass x * Real.log (P.mass x / Q.mass x)) := by
      refine sum_congr rfl fun y _ => ?_
      simp only [joint]
      rcases ((T x).nonneg y).eq_or_lt with hz|hp
      · simp [← hz]
      rw [mul_div_mul_right _ _ hp.ne']
      ring
    _ = _ := by rw [← sum_mul,total,one_mul]

variable [DecidableEq Γ]

def step := (P.joint T).map Prod.snd

theorem step_mass (y : Γ) : (P.step T).mass y = ∑ x, P.mass x * (T x).mass y := by
  simp [step,joint,map,sum_filter,Fintype.sum_prod_type]

theorem step_supported (h : P.Supported Q) : (P.step T).Supported (Q.step T) :=
  (P.joint T).map_supported _ _ (P.joint_support Q T h)

theorem step_chain (h : P.Supported Q) :
    P.kl Q h = (P.step T).kl (Q.step T) (P.step_supported Q T h) +
      (P.joint T).hidden (Q.joint T) Prod.snd (P.joint_support Q T h) :=
  (P.joint_kl Q T h).symm.trans ((P.joint T).kl_chain _ Prod.snd _)

theorem step_le (h : P.Supported Q) :
    (P.step T).kl (Q.step T) (P.step_supported Q T h) ≤ P.kl Q h := by
  rw [P.step_chain Q T h]
  exact le_add_of_nonneg_right (hidden_nonneg _ _ _ _)

variable [DecidableEq Ω] (K : Ω → Law Ω) [DecidableEq Y] (f : Ω → Y)

theorem step_stationary (h : P.Supported Q) (hs : Q.step K = Q) :
    (P.step K).Supported Q := by simpa only [hs] using P.step_supported Q K h

theorem reset_cost (h : P.Supported Q) (hs : Q.step K = Q) :
    let R := P.step K
    let hr := P.step_stationary Q K h hs
    let F := R.refresh Q f hr
    let hf : F.Supported Q := R.refresh_supported Q f hr
    P.kl Q h - F.kl Q hf = (P.kl Q h - R.kl Q hr) + R.hidden Q f hr ∧
    0 ≤ P.kl Q h - R.kl Q hr ∧ 0 ≤ R.hidden Q f hr ∧ F.kl Q hf ≤ P.kl Q h := by
  dsimp only
  have he := Law.kl_congr (P.step K) _ (P.step_supported Q K h) (P.step_stationary Q K h hs) rfl hs
  have hi := (he.symm.le.trans (P.step_le Q K h))
  have hn := (P.step K).hidden_nonneg Q f (P.step_stationary Q K h hs)
  refine ⟨?_,sub_nonneg.mpr hi,hn,?_⟩
  · rw [kl_refresh,kl_chain (P.step K) Q f]
    ring
  rw [kl_refresh]
  exact ((P.step K).kl_map_le Q f _).trans hi

end Distinctions.FiniteProbInfo.Law
