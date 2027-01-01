module

public import Distinctions.Probe.Monogamy
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# One Local Probe, §24. Fixed decoding of a joint record

The finite record is a function of each joint remote outcome. A decoder
assigns to every record value the probability of guessing plus. We derive
the success formula, optimize it over all private coins, and bound the
result in terms of the measured CHSH score. A zero-probability record
value needs no special convention.
-/

noncomputable section
namespace Distinctions.Probe

variable {Ω Δ : Type} [Fintype Ω] [Fintype Δ] [DecidableEq Δ]

namespace Remote

variable (S : Remote Ω)

def plus (x : Fin 2) (w : Ω) := (S.mass w + S.m x w) / 2

def minus (x : Fin 2) (w : Ω) := (S.mass w - S.m x w) / 2

theorem probabilities (x : Fin 2) (w : Ω) :
    0 ≤ S.plus x w ∧ 0 ≤ S.minus x w ∧ S.plus x w + S.minus x w = S.mass w := by
  have h := abs_le.mp (S.abs_m_le x w)
  unfold plus minus
  constructor
  · linarith
  exact ⟨by linarith, by ring⟩

/-- Unnormalized plus-minus imbalance at one record value. -/
def imbalance (label : Ω → Δ) (x : Fin 2) (r : Δ) :=
  ∑ w ∈ Finset.univ.filter (fun w => label w = r), S.m x w

theorem corr_label (label : Ω → Δ) (d : Δ → ℝ) (x : Fin 2) :
    S.corr (d ∘ label) x = ∑ r, d r * S.imbalance label x r := by
  rw [corr, ← Finset.sum_fiberwise Finset.univ label]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [imbalance, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Function.comp_apply, (Finset.mem_filter.mp hw).2]

end Remote

/-- Each label may use its own private coin. -/
def Decoder (d : Δ → ℝ) := ∀ r, d r ∈ Set.Icc (0 : ℝ) 1

def signedGuess (d : Δ → ℝ) (r : Δ) := 2 * d r - 1

omit [Fintype Ω] [Fintype Δ] [DecidableEq Δ] in
theorem Decoder.signed {d : Δ → ℝ} (hd : Decoder d) (label : Ω → Δ) :
    Signed (signedGuess d ∘ label) := by
  intro w
  obtain ⟨h₁,h₂⟩ := hd (label w)
  rw [Function.comp_apply, signedGuess, abs_le]
  constructor <;> linarith

/-- A jointly readable record at both Bob settings. Marginal equality of
Alice with the record implies the imbalance equality used here. -/
structure Record (Ω Δ : Type) [Fintype Ω] [Fintype Δ] [DecidableEq Δ] where
  data : Fin 2 → Remote Ω
  bob : Fin 2 → Ω → ℝ
  label : Fin 2 → Ω → Δ
  hb : ∀ y, Signed (bob y)
  common : (data 0).overlap = (data 1).overlap
  stable : ∀ x r, (data 0).imbalance (label 0) x r = (data 1).imbalance (label 1) x r

namespace Record

variable (P : Record Ω Δ)

def score := (P.data 0).score (P.data 1) (P.bob 0) (P.bob 1)

/-- Success probability under the joint distribution of Alice and the record. -/
def success (x : Fin 2) (d : Δ → ℝ) (y : Fin 2) :=
  ∑ w, (d (P.label y w) * (P.data y).plus x w +
    (1 - d (P.label y w)) * (P.data y).minus x w)

theorem success_eq (x : Fin 2) (d : Δ → ℝ) (y : Fin 2) :
    P.success x d y = (1 + (P.data y).corr (signedGuess d ∘ P.label y) x) / 2 := by
  rw [success, Remote.corr]
  conv_rhs => rw [← (P.data y).normalized, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Remote.plus, Remote.minus, Function.comp_apply, signedGuess]
  ring

theorem same_corr (g : Δ → ℝ) (x : Fin 2) :
    (P.data 0).corr (g ∘ P.label 0) x = (P.data 1).corr (g ∘ P.label 1) x := by
  simp only [Remote.corr_label, P.stable]

theorem same_success (x : Fin 2) (d : Δ → ℝ) :
    P.success x d 0 = P.success x d 1 := by
  rw [success_eq, success_eq, P.same_corr]

def guessProb (x : Fin 2) :=
  (1 + ∑ r, |(P.data 0).imbalance (P.label 0) x r|) / 2

def best (x : Fin 2) (r : Δ) :=
  if 0 ≤ (P.data 0).imbalance (P.label 0) x r then (1 : ℝ) else 0

theorem best_decoder (x : Fin 2) : Decoder (P.best x) := by
  intro r
  unfold best
  split <;> simp

theorem best_success (x : Fin 2) : P.success x (P.best x) 0 = P.guessProb x := by
  rw [success_eq, Remote.corr_label, guessProb]
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold signedGuess best
  split
  · rename_i h
    rw [abs_of_nonneg h]
    ring
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h)]
    ring

/-- A deterministic maximum-likelihood rule is optimal over all stochastic
decodings, including constant guesses. -/
theorem optimal (x : Fin 2) :
    IsGreatest {p | ∃ d, Decoder d ∧ P.success x d 0 = p} (P.guessProb x) := by
  refine ⟨⟨P.best x, P.best_decoder x, P.best_success x⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  rw [success_eq, Remote.corr_label, guessProb]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  refine add_le_add le_rfl (Finset.sum_le_sum fun r _ => ?_)
  have h : |signedGuess d r| ≤ 1 := hd.signed (id : Δ → Δ) r
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h



/-- Record tradeoff for any fixed private coin, before optimization. -/
theorem tradeoff (x : Fin 2) {d : Δ → ℝ} (hd : Decoder d) :
    P.score ^ 2 + (2 * (2 * P.success x d 0 - 1)) ^ 2 ≤ 8 := by
  have h := (P.data 0).record_monogamy (P.data 1) P.common (P.hb 0) (P.hb 1)
    (hd.signed (P.label 0)) (hd.signed (P.label 1)) (P.same_corr (signedGuess d)) x
  have he : 2 * P.success x d 0 - 1 = (P.data 0).corr (signedGuess d ∘ P.label 0) x := by
    rw [success_eq]
    ring
  rw [he]
  exact h

theorem half_le_guess (x : Fin 2) : 1 / 2 ≤ P.guessProb x := by
  have h : 0 ≤ ∑ r, |(P.data 0).imbalance (P.label 0) x r| :=
    Finset.sum_nonneg fun r _ => abs_nonneg _
  unfold guessProb
  linarith

/-- Section 24, including the trivial cap at one for small Bell scores. -/
theorem guess_bound (x : Fin 2) :
    P.guessProb x ≤ min 1 ((1 + Real.sqrt (2 - P.score ^ 2 / 4)) / 2) := by
  rw [← P.best_success x]
  refine le_min ?_ ?_
  · rw [success_eq]
    have h := (P.data 0).abs_corr_le ((P.best_decoder x).signed (P.label 0)) x
    linarith [(abs_le.mp h).2]
  · have h : (2 * P.success x (P.best x) 0 - 1) ^ 2 ≤ 2 - P.score ^ 2 / 4 := by
      linarith only [P.tradeoff x (P.best_decoder x)]
    have hr := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq_eq_abs] at hr
    linarith only [(le_abs_self _).trans hr]

/-- Every decoding obeys the same cap, under either Bob setting. -/
theorem success_bound (x y : Fin 2) {d : Δ → ℝ} (hd : Decoder d) :
    P.success x d y ≤ min 1 ((1 + Real.sqrt (2 - P.score ^ 2 / 4)) / 2) := by
  have h := ((P.optimal x).2 (show P.success x d 0 ∈ _ from ⟨d, hd, rfl⟩)).trans (P.guess_bound x)
  fin_cases y
  · exact h
  · exact (P.same_success x d).symm.trans_le h

/-- The 2.8 example uses exact rational arithmetic. -/
theorem score_28 (h : 14 / 5 ≤ |P.score|) (x : Fin 2) : P.guessProb x ≤ 3 / 5 := by
  have hs : 2 - P.score ^ 2 / 4 ≤ (1 / 5 : ℝ) ^ 2 := by
    nlinarith [sq_abs P.score]
  have hr := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 5)] at hr
  exact (P.guess_bound x).trans ((min_le_right _ _).trans (by linarith))

theorem maximal_score (h : P.score ^ 2 = 8) (x : Fin 2) : P.guessProb x = 1 / 2 := by
  refine le_antisymm ((P.guess_bound x).trans ((min_le_right _ _).trans ?_)) (P.half_le_guess x)
  norm_num [h]

end Record

end Distinctions.Probe
