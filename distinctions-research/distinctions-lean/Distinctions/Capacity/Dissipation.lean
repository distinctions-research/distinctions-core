module

public import Distinctions.Capacity.Current
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Dissipation at strictly positive mass profiles

The differential statement applies to any differentiable trajectory
satisfying the forward equation at the time being tested. The zero
criterion first gives balance on each edge. Connectedness is only
needed to infer one common scale.
-/
noncomputable section
namespace Distinctions.Capacity
open Finset Real FiniteProbInfo
variable {ι : Type*} {T : ι → ι → ℝ} {μ p : ι → ℝ}

def Rates (T : ι → ι → ℝ) : Prop := ∀ i j, i ≠ j → 0 ≤ T i j

def edgeLoss (T : ι → ι → ℝ) (μ p : ι → ℝ) (i j : ι) : ℝ :=
  μ i * T i j * (p i / μ i - p j / μ j) * (log (p i / μ i) - log (p j / μ j))

private theorem log_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a-b) * (log a - log b) := by
  rcases le_total a b with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (log_le_log ha h))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log hb h))

theorem edgeLoss_nonneg (hr : Rates T) (hm : Positive μ) (hp : Positive p) (i j : ι) :
    0 ≤ edgeLoss T μ p i j := by
  by_cases he : i = j
  · simp [edgeLoss,he]
  rw [edgeLoss,mul_assoc]
  exact mul_nonneg (mul_nonneg (hm i).le (hr i j he))
    (log_product (div_pos (hp i) (hm i)) (div_pos (hp j) (hm j)))

theorem Balanced.edgeLoss_zero_iff (h : Balanced T μ) (hp : Positive p) (i j : ι) :
    edgeLoss T μ p i j = 0 ↔ current T p i j = 0 := by
  rw [edgeLoss,← h.current_eq]
  constructor
  · intro hz
    rcases mul_eq_zero.mp hz with he|he
    · exact he
    have heq := log_injOn_pos (show 0 < p i / μ i from div_pos (hp i) (h.pos i))
      (show 0 < p j / μ j from div_pos (hp j) (h.pos j)) (sub_eq_zero.mp he)
    rw [h.current_eq,heq,sub_self,mul_zero]
  · intro he
    rw [he,zero_mul]

variable [Fintype ι]

def dissipation (T : ι → ι → ℝ) (μ p : ι → ℝ) := (∑ i, ∑ j, edgeLoss T μ p i j) / 2

theorem dissipation_nonneg (hr : Rates T) (hm : Positive μ) (hp : Positive p) :
    0 ≤ dissipation T μ p :=
  div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => edgeLoss_nonneg hr hm hp i j)
    (by norm_num)

theorem Balanced.dissipation_zero_iff (h : Balanced T μ) (hr : Rates T) (hp : Positive p) :
    dissipation T μ p = 0 ↔ Balanced T p := by
  have hn := fun i => sum_nonneg (s:=univ) fun j _ => edgeLoss_nonneg hr h.pos hp i j
  rw [dissipation,div_eq_zero_iff,or_iff_left (by norm_num : ¬(2:ℝ) = 0),
    sum_eq_zero_iff_of_nonneg (fun i _ => hn i)]
  constructor
  · intro he
    refine ⟨hp,fun i j => ?_⟩
    have hij := (sum_eq_zero_iff_of_nonneg
      (fun j _ => edgeLoss_nonneg hr h.pos hp i j)).mp (he i (mem_univ i)) j (mem_univ j)
    exact sub_eq_zero.mp ((h.edgeLoss_zero_iff hp i j).mp hij)
  · intro h' i _
    exact sum_eq_zero fun j _ => (h.edgeLoss_zero_iff hp i j).mpr
      (sub_eq_zero.mpr (h'.balance i j))

theorem Balanced.dissipation_connected (h : Balanced T μ) (hr : Rates T) (hp : Positive p)
    (hc : Connected (Active T)) :
    dissipation T μ p = 0 ↔ ∃ c : ℝ, 0 < c ∧ ∀ i, p i = c * μ i := by
  rw [h.dissipation_zero_iff hr hp]
  constructor
  · exact fun k => h.proportional k hc
  · rintro ⟨c,hc',e⟩
    rw [funext e]
    exact h.scale hc'

theorem Balanced.dissipation_law {M P : Law ι} (h : Balanced T M.mass)
    (hr : Rates T) (hp : Positive P.mass) (hc : Connected (Active T)) :
    dissipation T M.mass P.mass = 0 ↔ P = M := by
  constructor
  · intro hz
    obtain ⟨c,_,he⟩ := (h.dissipation_connected hr hp hc).mp hz
    have htotal := P.total
    rw [funext he,← mul_sum,M.total,mul_one] at htotal
    exact Law.ext (funext fun i => by rw [he,htotal,one_mul])
  · rintro rfl
    exact (h.dissipation_zero_iff hr hp).mpr h

/-- Ambient expression used when differentiating. Its interpretation
as KL below uses probability laws with supported mass. -/
def entropy (μ p : ι → ℝ) := ∑ i, p i * log (p i / μ i)

theorem entropy_eq_kl (P M : Law ι) (h : P.Supported M) :
    entropy M.mass P.mass = P.kl M h := rfl

private theorem summand_deriv {t c v : ℝ} {f : ℝ → ℝ} (hc : 0 < c)
    (hp : 0 < f t) (h : HasDerivAt f v t) :
    HasDerivAt (fun s => f s * log (f s / c)) (v * log (f t / c) + v) t := by
  have he := h.mul ((h.div_const c).log (div_pos hp hc).ne')
  convert he using 1
  field_simp [hp.ne',hc.ne']

theorem Balanced.entropy_deriv (h : Balanced T μ) {f : ℝ → ι → ℝ} {t : ℝ}
    (hp : Positive (f t)) (hf : ∀ i, HasDerivAt (fun s => f s i) (generator T (f t) i) t) :
    HasDerivAt (fun s => entropy μ (f s)) (-dissipation T μ (f t)) t := by
  have hd : HasDerivAt (fun s => entropy μ (f s))
      (∑ i, (generator T (f t) i * log (f t i / μ i) + generator T (f t) i)) t :=
    HasDerivAt.sum fun i _ => summand_deriv (h.pos i) (hp i) (hf i)
  have he := generator_pairing T (f t) (fun i => log (f t i / μ i))
  simp only [h.current_eq] at he
  rw [sum_add_distrib,generator_total,add_zero] at hd
  unfold dissipation edgeLoss
  rw [← he,neg_neg]
  exact hd

end Distinctions.Capacity
