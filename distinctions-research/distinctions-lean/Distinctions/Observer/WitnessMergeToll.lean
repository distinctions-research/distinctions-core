module

public import Distinctions.Observer.WitnessMergePrice

@[expose] public section

/-!
# A launch or output surcharge

The cost of a single date window can be a Boolean indicator. Different
blocks may choose different explanations of their forced failures.
-/

noncomputable section
namespace Distinctions.Observer.WitnessMerge.Price

open Finset Real
variable {I A W : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype W]
    [Nonempty A] [Nonempty W]

def Toll (f : (I → A) → (I → W)) (good : W → Prop)
    (pay : (I → A) → I → ℝ) (i : I) : Prop :=
  (∃ a : A, ∀ x, x i = a → 1 ≤ pay x i) ∨
    ∃ z : W, good z ∧ ∀ x, f x i = z → 1 ≤ pay x i

omit [Fintype I] [DecidableEq I] in
/-- A code for the input and a code for the output. If the charge is
on one input value, use the input code twice. That covers the small
normalization loss incurred by keeping every quiet output word. -/
theorem surcharge (f : (I → A) → (I → W)) (good : W → Prop) [DecidablePred good]
    (pay : (I → A) → I → ℝ)
    (size : (∑ w, if good w then (1:ℝ) else 0) = Fintype.card A)
    (nn : ∀ x i, 0 ≤ pay x i) (bad : ∀ x i, ¬good (f x i) → 1 ≤ pay x i)
    (i : I) (case_i : Toll f good pay i) :
    ∃ (u : A → ℝ) (v : W → ℝ), (∀ a, 0 < u a) ∧ (∀ w, 0 < v w) ∧
      (∑ a, u a) ≤ Fintype.card A ∧ (∑ w, v w) ≤ Fintype.card A ∧
      ∀ x, ((1/2) / (Fintype.card A : ℝ)) - 3 * log (2*Fintype.card W) * pay x i ≤
        2 * log (u (x i)) + log (v (f x i)) := by
  classical
  have hq : 1 ≤ (Fintype.card A : ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)
  have hm : 1 ≤ (Fintype.card W : ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card W from Fintype.card_pos)
  have less : (Fintype.card A : ℝ) ≤ Fintype.card W := by
    rw [← size]
    calc
      _ ≤ ∑ _w : W, (1:ℝ) := sum_le_sum fun _ _ => by split <;> norm_num
      _ = _ := by simp
  have logcmp := log_le_log (show (0:ℝ) < 2 * Fintype.card A by linarith)
      (show (2:ℝ) * Fintype.card A ≤ 2 * Fintype.card W by linarith)
  rcases case_i with ⟨a,ha⟩|⟨z,hz,h⟩
  · have cnt : (∑ y : A, if y ≠ a then (1:ℝ) else 0) = Fintype.card A - (1:ℝ) := by
      have eq (y : A) : (if y ≠ a then (1:ℝ) else 0) = 1 - (if y = a then 1 else 0) := by
        by_cases he : y = a <;> simp [he]
      simp_rw [eq]
      rw [sum_sub_distrib, Fintype.sum_ite_eq' a (fun _ => (1:ℝ))]
      simp
    obtain ⟨u,up,um,ub⟩ := bet hq hq rfl (fun y : A => y ≠ a) le_rfl cnt
    obtain ⟨v,vp,vm,vb⟩ := bet hq hm rfl good (s:=0) zero_le_one (by simpa using size)
    refine ⟨u,v,up,vp,um,vm,?_⟩
    intro x
    have a1 := ub (x i) (pay x i) (nn x i) (fun e => ha x (not_not.mp e))
    have a2 := vb (f x i) (pay x i) (nn x i) (bad x i)
    rw [show (1:ℝ)-1/2=1/2 by norm_num] at a1
    rw [zero_sub, neg_div] at a2
    linarith [mul_le_mul_of_nonneg_right logcmp (nn x i)]
  · have cnt : (∑ w, if good w ∧ w ≠ z then (1:ℝ) else 0) = Fintype.card A - (1:ℝ) := by
      have eq (w : W) : (if good w ∧ w ≠ z then (1:ℝ) else 0) =
          (if good w then 1 else 0) - (if w = z then 1 else 0) := by
        by_cases he : w = z
        · subst w; simp [hz]
        simp [he]
      simp_rw [eq]
      rw [sum_sub_distrib, size, Fintype.sum_ite_eq' z (fun _ => (1:ℝ))]
    obtain ⟨v,pos,mass,bound⟩ := bet hq hm rfl (fun w => good w ∧ w ≠ z) le_rfl cnt
    refine ⟨fun _ => 1,v,fun _ => one_pos,pos,by simp,mass,?_⟩
    intro x
    have p := bound (f x i) (pay x i) (nn x i) (fun fail => by
        by_cases g : good (f x i)
        · exact h x (Classical.byContradiction fun ne => fail ⟨g,ne⟩)
        exact bad x i g)
    rw [show (1:ℝ)-1/2=1/2 by norm_num] at p
    rw [log_one]
    linarith [mul_nonneg (log_nonneg (show (1:ℝ) ≤ 2 * Fintype.card W by linarith)) (nn x i)]

theorem price (f : (I → A) → (I → W)) (inj : Function.Injective f)
    (good : W → Prop) [DecidablePred good] (pay : (I → A) → I → ℝ)
    (size : (∑ w, if good w then (1:ℝ) else 0) = Fintype.card A)
    (nn : ∀ x i, 0 ≤ pay x i) (bad : ∀ x i, ¬good (f x i) → 1 ≤ pay x i)
    (due : ∀ i, Toll f good pay i)
    (p : (I → A) → ℝ) (pn : ∀ x, 0 ≤ p x)
    (total : ∑ x, p x = Fintype.card (I → A)) :
    (Fintype.card (I → A) : ℝ) * (Fintype.card I * ((1/2) / (Fintype.card A : ℝ))) ≤
      3 * cost p + 3 * log (2*Fintype.card W) * ∑ x, p x * ∑ i, pay x i := by
  choose u v up vp um vm proof using fun i => surcharge f good pay size nn bad i (due i)
  have old := capital (fun x : I → A => x) (fun _ _ h => h) p pn total u up um
  have new := capital f inj p pn total v vp vm
  have claim (x : I → A) := sum_le_sum (s := univ) fun i _ => proof i x
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at claim
  have h := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (claim x) (pn x)
  simp only [mul_sub,mul_add, sum_sub_distrib,sum_add_distrib] at h
  rw [← sum_mul, total] at h
  simp_rw [mul_left_comm (p _) (3 * log (2*↑(Fintype.card W))), mul_left_comm (p _) 2] at h
  rw [← mul_sum, ← mul_sum] at h
  linarith

end Distinctions.Observer.WitnessMerge.Price
