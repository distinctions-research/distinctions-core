module

public import Distinctions.Capacity.Dissipation
public import Distinctions.Memory.Flow

@[expose] public section

/-!
# The exact criterion for a positive finite transport law

The generator conserves mass for every signed response. Forward
evolution takes every probability law to a probability law exactly
when the off-diagonal rates are nonnegative. This is a sign test,
independent of the detailed balance test.
-/
noncomputable section
namespace Distinctions.Capacity
open Finset Filter Topology NormedSpace FiniteProbInfo

variable {ι : Type*} [Fintype ι] {T : ι → ι → ℝ} {p μ : ι → ℝ}

/-- Exponential evolution of mass vectors. -/
def evolve (T : ι → ι → ℝ) (t : ℝ) := exp ℝ (t • generator T)

@[simp] theorem evolve_zero (T : ι → ι → ℝ) : evolve T 0 = 1 := by simp [evolve]

set_option synthInstance.maxHeartbeats 90000 in
theorem evolve_add (T : ι → ι → ℝ) (s t : ℝ) :
    evolve T (s+t) = evolve T s * evolve T t := by
  unfold evolve
  rw [add_smul,exp_add_of_commute (((Commute.refl (generator T)).smul_left s).smul_right t)]

theorem evolve_deriv (T : ι → ι → ℝ) (p : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => evolve T s p i) (generator T (evolve T t p) i) t := by
  let ev : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hd := (hasDerivAt_exp_smul_const' (generator T) t).clm_apply (hasDerivAt_const t p)
  simp only [map_zero,add_zero,ContinuousLinearMap.mul_apply] at hd
  exact ev.hasFDerivAt.comp_hasDerivAt t hd

def euler (T : ι → ι → ℝ) (s : ℝ) := 1 + s • generator T

theorem euler_powers (T : ι → ι → ℝ) (t : ℝ) :
    Tendsto (fun n : ℕ => euler T (t/n) ^ n) atTop (𝓝 (evolve T t)) := by
  apply Memory.Flow.powers (L:=euler T) (by simp [euler])
  simpa only [one_smul,euler] using
    (((hasDerivAt_id' (0:ℝ)).smul_const (generator T)).const_add 1)

private theorem euler_apply (T : ι → ι → ℝ) (p : ι → ℝ) (t : ℝ) :
    Tendsto (fun n : ℕ => (euler T (t/n) ^ n) p) atTop (𝓝 (evolve T t p)) :=
  (continuous_id.clm_apply (continuous_const (y:=p))).continuousAt.tendsto.comp (euler_powers T t)

theorem evolve_total (T : ι → ι → ℝ) (p : ι → ℝ) (t : ℝ) :
    ∑ i, evolve T t p i = ∑ i, p i := by
  have he (s : ℝ) (q : ι → ℝ) : ∑ i, euler T s q i = ∑ i, q i := by
    change ∑ i, (q i + s * generator T q i) = _
    rw [sum_add_distrib,← mul_sum,generator_total,mul_zero,add_zero]
  have hp (s : ℝ) (n : ℕ) : ∑ i, (euler T s ^ n) p i = ∑ i, p i := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',ContinuousLinearMap.mul_apply,he,ih]
  have ht := tendsto_pi_nhds.mp (euler_apply T p t)
  have hs := tendsto_finset_sum univ (fun i _ => ht i)
  exact tendsto_nhds_unique hs (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (hp (t/n) n).symm))

theorem Balanced.fixed (h : Balanced T μ) (t : ℝ) : evolve T t μ = μ := by
  have he (s : ℝ) : euler T s μ = μ := by simp [euler,h.stationary]
  have hp (s : ℝ) (n : ℕ) : (euler T s ^ n) μ = μ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',ContinuousLinearMap.mul_apply,ih,he]
  exact tendsto_nhds_unique (euler_apply T μ t) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (hp (t/n) n).symm))

theorem Rates.forward (h : Rates T) (hp : ∀ i, 0 ≤ p i) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    0 ≤ evolve T t p i := by
  classical
  let loss (k : ι) := ∑ j ∈ univ.erase k, T k j
  have step (s : ℝ) (hs : 0 ≤ s) (hb : ∀ k, s * loss k ≤ 1)
      (q : ι → ℝ) (hq : ∀ k, 0 ≤ q k) (k : ι) : 0 ≤ euler T s q k := by
    have he : generator T q k = (∑ j ∈ univ.erase k, q j * T j k) - q k * loss k := by
      rw [generator_apply,← sum_erase_add univ _ (mem_univ k)]
      simp only [current,sub_self,add_zero,sum_sub_distrib,loss,mul_sum]
    change 0 ≤ q k + s * generator T q k
    rw [he]
    have hh : 0 ≤ ∑ j ∈ univ.erase k, q j * T j k :=
      sum_nonneg fun j hj => mul_nonneg (hq j) (h j k (mem_erase.mp hj).1)
    linarith only [mul_nonneg hs hh,mul_nonneg (hq k) (sub_nonneg.mpr (hb k))]
  have limit : Tendsto (fun n : ℕ => t / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, ∀ k, t / n * loss k ≤ 1 := by
    refine Filter.eventually_all.mpr fun k => ?_
    exact (limit.mul_const (loss k)).eventually_le_const (by simp)
  apply ge_of_tendsto (tendsto_pi_nhds.mp (euler_apply T p t) i)
  filter_upwards [hev] with n hn
  have hpow (m : ℕ) (j : ι) : 0 ≤ (euler T (t/n) ^ m) p j := by
    induction m generalizing j with
    | zero => simpa using hp j
    | succ m ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      exact step _ (div_nonneg ht (Nat.cast_nonneg _)) hn _ ih j
  exact hpow n i

/-- Test all input laws. Even point masses at infinitesimal positive
times suffice for the necessity direction. -/
theorem rates_iff :
    Rates T ↔ ∀ P : Law ι, ∀ t : ℝ, 0 ≤ t → ∃ Q : Law ι, Q.mass = evolve T t P.mass := by
  classical
  constructor
  · intro hr P t ht
    exact ⟨⟨_,hr.forward P.nonneg ht,(evolve_total T P.mass t).trans P.total⟩,rfl⟩
  intro h i j hij
  let P : Law ι := ⟨fun k => if i = k then 1 else 0,fun k => by dsimp only; split <;> simp,by simp⟩
  have hp : P.mass j = 0 := if_neg hij
  have he : generator T P.mass j = T i j := by
    rw [generator_apply]
    simp only [current,hp,zero_mul,sub_zero]
    simp [P,ite_mul]
  rw [← he]
  have hd := (evolve_deriv T P.mass 0 j).tendsto_slope_zero_right
  simp only [zero_add,evolve_zero,ContinuousLinearMap.one_apply,hp,sub_zero,smul_eq_mul] at hd
  apply ge_of_tendsto hd
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  obtain ⟨Q,hQ⟩ := h P t ht'.le
  rw [← hQ]
  exact mul_nonneg (inv_pos.mpr ht').le (Q.nonneg j)

end Distinctions.Capacity
