module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite probability and information

Real weights on any finite alphabet, including `Fin n`. Logarithms are natural.
A proof of support inclusion is required to form real-valued KL. This prevents
the total convention for division by zero from erasing singular observations.
-/

noncomputable section
open Finset
namespace Distinctions.FiniteProbInfo

@[ext] structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

variable {Ω : Type*} [Fintype Ω]

namespace Law

variable (P : Law Ω) (X Y : Ω → ℝ)

def mean : ℝ := ∑ i, P.mass i * X i

def cov : ℝ := P.mean (fun i => X i * Y i) - P.mean X * P.mean Y

def variance : ℝ := P.cov X X

@[simp] theorem mean_const (c : ℝ) : P.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, P.total, one_mul]

theorem mean_nonneg (h : ∀ i, 0 ≤ X i) : 0 ≤ P.mean X :=
  sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (h i)

theorem mean_congr {f g : Ω → ℝ} (h : ∀ i, f i = g i) : P.mean f = P.mean g :=
  congrArg P.mean (funext h)

theorem mean_add : P.mean (fun i => X i + Y i) = P.mean X + P.mean Y := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub : P.mean (fun i => X i - Y i) = P.mean X - P.mean Y := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_scale (c : ℝ) : P.mean (fun i => c * X i) = c * P.mean X := by
  simp only [mean, mul_left_comm c, mul_sum]

theorem cov_centered :
    P.cov X Y = P.mean (fun i => (X i - P.mean X) * (Y i - P.mean Y)) := by
  calc
    _ = P.mean (fun i => X i * Y i - P.mean X * Y i - P.mean Y * X i +
        P.mean X * P.mean Y) := by
      rw [mean_add, mean_sub, mean_sub, mean_const, mean_scale, mean_scale, cov]
      ring
    _ = _ := P.mean_congr fun i => by ring

theorem variance_nonneg : 0 ≤ P.variance X := by
  rw [variance, cov_centered]
  exact P.mean_nonneg _ fun _ => mul_self_nonneg _

theorem jensen {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) (hs : ∀ i, X i ∈ s) :
    f (P.mean X) ≤ P.mean (fun i => f (X i)) := by
  simpa only [mean, smul_eq_mul] using
    hf.map_sum_le (fun i _ => P.nonneg i) P.total (fun i _ => hs i)

end Law

/-- Supporting line for the relative entropy summand at ratio `t`. -/
private theorem tangent {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a → 0 < b) (ht : 0 < t) :
    a * Real.log t + a - t * b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simpa using mul_nonneg ht.le hb
  have h' := hs h
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos h (mul_pos ht h'))
  rw [Real.log_div h.ne' (mul_pos ht h').ne', Real.log_mul ht.ne' h'.ne', inv_div] at hl
  rw [Real.log_div h.ne' h'.ne']
  have hh := mul_le_mul_of_nonneg_left hl h.le
  rw [mul_sub, mul_div_cancel₀ _ h.ne'] at hh
  linarith

private theorem support_sum {ι : Type*} {s : Finset ι} {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hs : ∀ i ∈ s, 0 < a i → 0 < b i) (h : 0 < ∑ i ∈ s, a i) :
    0 < ∑ i ∈ s, b i := by
  have hn := mt (sum_eq_zero_iff_of_nonneg ha).mpr h.ne'
  push_neg at hn
  obtain ⟨i, hi, hne⟩ := hn
  exact sum_pos' hb ⟨i, hi, hs i hi ((ha i hi).lt_of_ne hne.symm)⟩

/-- Log-sum on an arbitrary finite set, including empty sets and zero masses. -/
theorem log_sum {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hs : ∀ i ∈ s, 0 < a i → 0 < b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  rcases (sum_nonneg ha).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact sum_nonneg fun i hi => by
      rw [(sum_eq_zero_iff_of_nonneg ha).mp h.symm i hi, zero_mul]
  have h' := support_sum ha hb hs h
  have hd := div_pos h h'
  have hsum := sum_le_sum (s := s) fun i hi => tangent (ha i hi) (hb i hi) (hs i hi) hd
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum,
      div_mul_cancel₀ _ h'.ne', add_sub_cancel_right] at hsum
  exact hsum

namespace Law

variable (P Q : Law Ω)

/-- Absolute continuity of P with respect to Q on the finite alphabet. -/
def Supported : Prop := ∀ i, 0 < P.mass i → 0 < Q.mass i

def kl (_ : P.Supported Q) : ℝ := ∑ i, P.mass i * Real.log (P.mass i / Q.mass i)

theorem kl_nonneg (h : P.Supported Q) : 0 ≤ P.kl Q h := by
  simpa only [kl, P.total, Q.total, div_one, Real.log_one, mul_zero] using
    log_sum univ (fun i _ => P.nonneg i) (fun i _ => Q.nonneg i) (fun i _ => h i)

theorem kl_eq_zero_iff (h : P.Supported Q) : P.kl Q h = 0 ↔ P = Q := by
  have le (i : Ω) (_ : i ∈ univ) :
      P.mass i - Q.mass i ≤ P.mass i * Real.log (P.mass i / Q.mass i) := by
    simpa using tangent (P.nonneg i) (Q.nonneg i) (h i) zero_lt_one
  constructor
  · intro he
    have eq := (sum_eq_sum_iff_of_le le).mp (by
      rw [sum_sub_distrib, P.total, Q.total, sub_self]
      exact he.symm)
    ext i
    have hi := eq i (mem_univ i)
    rcases (P.nonneg i).eq_or_lt with hp | hp
    · rw [← hp, zero_mul] at hi
      linarith
    have hq := h i hp
    by_contra hne
    have hl := Real.log_lt_sub_one_of_pos (div_pos hq hp)
      (mt (div_eq_one_iff_eq hp.ne').mp (Ne.symm hne))
    have hh := mul_lt_mul_of_pos_left hl hp
    rw [mul_sub, mul_div_cancel₀ _ hp.ne', Real.log_div hq.ne' hp.ne'] at hh
    rw [Real.log_div hp.ne' hq.ne'] at hi
    linarith
  · rintro rfl
    unfold kl
    exact sum_eq_zero fun i _ => by
      by_cases h0 : P.mass i = 0
      · rw [h0, zero_mul]
      rw [div_self h0, Real.log_one, mul_zero]

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (f : Ω → Γ)

def map : Law Γ where
  mass j := ∑ i ∈ univ.filter (fun i => f i = j), P.mass i
  nonneg _ := sum_nonneg fun i _ => P.nonneg i
  total := (sum_fiberwise univ f P.mass).trans P.total

theorem map_supported (h : P.Supported Q) : (P.map f).Supported (Q.map f) :=
  fun _ => support_sum (fun i _ => P.nonneg i) (fun i _ => Q.nonneg i) (fun i _ => h i)

/-- Deterministic coarse graining cannot increase relative entropy. -/
theorem kl_map_le (h : P.Supported Q) :
    (P.map f).kl (Q.map f) (P.map_supported Q f h) ≤ P.kl Q h := by
  unfold kl
  rw [← sum_fiberwise univ f (fun i => P.mass i * Real.log (P.mass i / Q.mass i))]
  exact sum_le_sum fun j _ => log_sum _ (fun i _ => P.nonneg i)
    (fun i _ => Q.nonneg i) (fun i _ => h i)

end Law
end Distinctions.FiniteProbInfo
