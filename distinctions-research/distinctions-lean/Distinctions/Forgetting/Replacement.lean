module

public import Distinctions.Core.FiniteProbInfo

@[expose] public section

/-!
# Conditional replacement and exact data processing

The Laws of Forgetting, §§3–5. Replace the hidden state with a draw from a
reference conditional law, keeping the observed report. Absolute continuity
is checked for each relative entropy. Empty fibers and zeros are allowed.
-/
noncomputable section
open Finset
namespace Distinctions.FiniteProbInfo.Law

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
  (P Q : Law Ω)

theorem supported_self : P.Supported P := fun _ => id

theorem kl_self : P.kl P P.supported_self = 0 :=
  (P.kl_eq_zero_iff P P.supported_self).mpr rfl

theorem mean_on_support {X Y : Ω → ℝ} (h : ∀ i, 0 < P.mass i → X i = Y i) :
    P.mean X = P.mean Y := by
  refine sum_congr rfl fun i _ => ?_
  rcases (P.nonneg i).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul]
  rw [h i hp]

variable [DecidableEq Γ] (f : Ω → Γ)

theorem mass_le_report (i : Ω) : P.mass i ≤ (P.map f).mass (f i) :=
  single_le_sum (f := P.mass) (fun j _ => P.nonneg j) (mem_filter.mpr ⟨mem_univ i,rfl⟩)

theorem report_pos (i : Ω) (hi : 0 < P.mass i) : 0 < (P.map f).mass (f i) :=
  hi.trans_le (P.mass_le_report f i)

theorem map_mean (Y : Γ → ℝ) : (P.map f).mean Y = P.mean (fun i => Y (f i)) := by
  unfold mean
  rw [← sum_fiberwise univ f (fun i => P.mass i * Y (f i))]
  refine sum_congr rfl fun j _ => ?_
  simp only [map,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

private theorem fill_fiber (a : Law Γ) (ha : a.Supported (Q.map f)) (j : Γ) :
    ∑ i ∈ univ.filter (fun i => f i = j),
      Q.mass i * (a.mass (f i) / (Q.map f).mass (f i)) = a.mass j := by
  calc
    _ = (Q.map f).mass j * (a.mass j / (Q.map f).mass j) := by
      change _ = (∑ i ∈ univ.filter (fun i => f i = j), Q.mass i) * _
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := by
      rcases (a.nonneg j).eq_or_lt with hz|hp
      · rw [← hz,zero_div,mul_zero]
      exact mul_div_cancel₀ _ (ha j hp).ne'

/-- Lift a supported report law through the reference conditional probabilities. -/
def fill (a : Law Γ) (ha : a.Supported (Q.map f)) : Law Ω where
  mass i := Q.mass i * (a.mass (f i) / (Q.map f).mass (f i))
  nonneg i := mul_nonneg (Q.nonneg i) (div_nonneg (a.nonneg _) ((Q.map f).nonneg _))
  total := by
    rw [← sum_fiberwise univ f]
    exact (sum_congr rfl fun j _ => Q.fill_fiber f a ha j).trans a.total

@[simp] theorem map_fill (a : Law Γ) (ha : a.Supported (Q.map f)) :
    (Q.fill f a ha).map f = a := by
  ext j
  exact Q.fill_fiber f a ha j

theorem fill_supported (a : Law Γ) (ha : a.Supported (Q.map f)) :
    (Q.fill f a ha).Supported Q := by
  intro i hi
  rcases (Q.nonneg i).eq_or_lt with hz|hp
  · simp [fill,← hz] at hi
  exact hp

/-- Full replacement is defined only for reports that the reference can realize. -/
def refresh (h : P.Supported Q) := Q.fill f (P.map f) (P.map_supported Q f h)

@[simp] theorem map_refresh (h : P.Supported Q) : (P.refresh Q f h).map f = P.map f :=
  Q.map_fill f _ _

theorem refresh_supported (h : P.Supported Q) : (P.refresh Q f h).Supported Q :=
  Q.fill_supported f _ _

theorem supported_refresh (h : P.Supported Q) : P.Supported (P.refresh Q f h) :=
  fun i hi => mul_pos (h i hi) (div_pos (P.report_pos f i hi) (Q.report_pos f i (h i hi)))

@[simp] theorem refresh_twice (h : P.Supported Q) :
    (P.refresh Q f h).refresh Q f (P.refresh_supported Q f h) = P.refresh Q f h := by
  ext i
  change Q.mass i * (((P.refresh Q f h).map f).mass (f i) / _) = _
  rw [map_refresh]
  rfl

@[simp] theorem refresh_self : P.refresh P f P.supported_self = P := by
  ext i
  change P.mass i * ((P.map f).mass (f i) / (P.map f).mass (f i)) = _
  rcases (P.nonneg i).eq_or_lt with hz|hp
  · rw [← hz,zero_mul]
  rw [div_self (P.report_pos f i hp).ne',mul_one]

/-- Relative entropy at the resolution of the report. -/
def visible (h : P.Supported Q) := (P.map f).kl (Q.map f) (P.map_supported Q f h)

/-- Relative entropy removed by a physical replacement. -/
def hidden (h : P.Supported Q) := P.kl (P.refresh Q f h) (P.supported_refresh Q f h)

theorem hidden_nonneg (h : P.Supported Q) : 0 ≤ P.hidden Q f h :=
  P.kl_nonneg _ _

theorem hidden_zero (h : P.Supported Q) : P.hidden Q f h = 0 ↔ P = P.refresh Q f h :=
  P.kl_eq_zero_iff _ _

theorem kl_chain (h : P.Supported Q) : P.kl Q h = P.visible Q f h + P.hidden Q f h := by
  let y (j : Γ) := Real.log ((P.map f).mass j / (Q.map f).mass j)
  change P.mean _ = (P.map f).mean y + P.mean _
  rw [P.map_mean f y,← mean_add]
  apply P.mean_on_support
  intro i hi
  have hx := h i hi
  have hp := P.report_pos f i hi
  have hq := Q.report_pos f i hx
  have hr := P.supported_refresh Q f h i hi
  rw [Real.log_div hi.ne' hx.ne',Real.log_div hi.ne' hr.ne']
  change _ = Real.log (_ / _) + (_ - Real.log (Q.mass i * (_ / _)))
  rw [Real.log_mul hx.ne' (div_pos hp hq).ne']
  ring

theorem kl_map_eq_iff (h : P.Supported Q) :
    P.visible Q f h = P.kl Q h ↔ P = P.refresh Q f h := by
  rw [← P.hidden_zero Q f h,P.kl_chain Q f h]
  exact ⟨fun hh => by linarith,fun hh => by rw [hh,add_zero]⟩

theorem kl_refresh (h : P.Supported Q) :
    (P.refresh Q f h).kl Q (P.refresh_supported Q f h) = P.visible Q f h := by
  rw [← ((P.refresh Q f h).kl_map_eq_iff Q f _).mpr (P.refresh_twice Q f h).symm]
  unfold visible kl
  rw [map_refresh]

end Distinctions.FiniteProbInfo.Law
