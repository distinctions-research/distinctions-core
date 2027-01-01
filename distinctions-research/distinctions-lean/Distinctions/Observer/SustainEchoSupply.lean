module

public import Distinctions.Observer.EncounterEntropyBalance

@[expose] public section

/-!
# The exact price of a correlated supply

For an arbitrary finite batch, compare its law with a product benchmark.
The divergence splits into the cost of changing the average letter law and
the remaining cost relative to independent draws from that average.
We allow structural zeros in the average, including a forbidden double.
Natural logarithms throughout this file.
-/

noncomputable section
namespace Distinctions.Observer.SustainEcho.Supply

open Real EncounterEntropy

structure Law (A : Type*) [Fintype A] where
  p : A → ℝ
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

variable {A : Type*} [Fintype A] {m : ℕ}

def independent (r : Law A) (m : ℕ) : Law (Fin m → A) where
  p w := ∏ i, r.p (w i)
  nonneg w := Finset.prod_nonneg fun i _ => r.nonneg (w i)
  total := by rw [← Fintype.sum_pow, r.total, one_pow]

/-- The average over the batch. No relationship between successive letters is assumed. -/
def Average (P : Law (Fin m → A)) (r : Law A) : Prop :=
  ∀ f : A → ℝ, (∑ w, P.p w * ∑ i, f (w i)) = m * ∑ a, r.p a * f a

theorem independent_average (r : Law A) : Average (independent r m) r := by
  intro f
  have one (i : Fin m) :
      (∑ w, (independent r m).p w * f (w i)) = ∑ a, r.p a * f a := by
    let g (j : Fin m) (a : A) := r.p a * (if j = i then f a else 1)
    have h := Fintype.prod_sum (κ := fun _ : Fin m => A) g
    have point (w : Fin m → A) : (∏ j, g j (w j)) = (independent r m).p w * f (w i) := by
      simp only [g, independent, Finset.prod_mul_distrib]
      simp
    have sum (j) : (∑ a, g j a) = if j = i then ∑ a, r.p a * f a else 1 := by
      by_cases e : j = i <;> simp [g, e, r.total]
    simpa only [sum, point, Finset.prod_ite_eq', Finset.mem_univ, if_true] using h.symm
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [one]

theorem support {P : Law (Fin m → A)} {r : Law A} (avg : Average P r)
    (w : Fin m → A) (positive : 0 < P.p w) (i : Fin m) : 0 < r.p (w i) := by
  classical
  let f (a : A) : ℝ := if a = w i then 1 else 0
  have nn (a) : 0 ≤ f a := by unfold f; split <;> norm_num
  have low : 0 < ∑ j, f (w j) := Finset.sum_pos' (fun j _ => nn _)
    ⟨i, Finset.mem_univ i, by simp [f]⟩
  have pos := lt_of_lt_of_le (mul_pos positive low)
    (Finset.single_le_sum (f := fun v => P.p v * ∑ j, f (v j))
      (fun v _ => mul_nonneg (P.nonneg v) (Finset.sum_nonneg fun j _ => nn _))
      (Finset.mem_univ w))
  rw [avg f] at pos
  rcases (r.nonneg (w i)).eq_or_lt with zero | h
  · simp [f, ← zero] at pos
  · exact h

theorem residual_nonneg (P R : Law A)
    (supp : ∀ w, 0 < P.p w → 0 < R.p w) : 0 ≤ divergence P.p R.p := by
  have one (w) : P.p w - R.p w ≤ P.p w * log (P.p w / R.p w) := by
    rcases (P.nonneg w).eq_or_lt with z | h
    · simpa [← z] using R.nonneg w
    have k := supp w h
    have t := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos k h)) h.le
    rw [log_div k.ne' h.ne', sub_mul _ 1, div_mul_cancel₀ _ h.ne'] at t
    rw [log_div h.ne' k.ne']
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun w _ => one w)
  rwa [Finset.sum_sub_distrib, P.total, R.total, sub_self] at h

/-- The exact residual includes both dependence and variation between dates. -/
theorem split_price (P : Law (Fin m → A)) (r q : Law A)
    (avg : Average P r) (qpos : ∀ a, 0 < q.p a) :
    divergence P.p (independent q m).p =
      m * divergence r.p q.p + divergence P.p (independent r m).p := by
  let f (a) := log (r.p a / q.p a)
  rw [show (m : ℝ) * divergence r.p q.p = ∑ w, P.p w * ∑ i, f (w i) from (avg f).symm]
  rw [divergence, divergence, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rcases (P.nonneg w).eq_or_lt with z | h
  · simp [← z]
  have rp (i) := support avg w h i
  have rpos := Finset.prod_pos (s := Finset.univ) (fun i _ => rp i)
  have productQ := Finset.prod_pos (s := Finset.univ) (fun i _ => qpos (w i))
  simp only [independent, f, log_div h.ne' productQ.ne', log_div h.ne' rpos.ne',
    log_prod _ _ (fun i _ => (rp i).ne'), log_prod _ _ (fun i _ => (qpos (w i)).ne'),
    log_div (rp _).ne' (qpos _).ne', Finset.sum_sub_distrib]
  ring

theorem lower (P : Law (Fin m → A)) (r q : Law A)
    (avg : Average P r) (qpos : ∀ a, 0 < q.p a) :
    m * divergence r.p q.p ≤ divergence P.p (independent q m).p := by
  rw [split_price P r q avg qpos]
  apply le_add_of_nonneg_right
  apply residual_nonneg
  exact fun w h => Finset.prod_pos (s := Finset.univ) fun i _ => support avg w h i

theorem attained (r q : Law A) (m : ℕ) (qpos : ∀ a, 0 < q.p a) :
    divergence (independent r m).p (independent q m).p = m * divergence r.p q.p := by
  rw [split_price _ r q (independent_average r) qpos, add_eq_left]
  unfold divergence
  apply Finset.sum_eq_zero
  intro w _
  rcases ((independent r m).nonneg w).eq_or_lt with h | h
  · simp [← h]
  · rw [div_self h.ne', log_one, mul_zero]


/-- Every change in the law gives a strictly positive residual, including
when the batch assigns zero to part of the reference support. -/
theorem residual_pos (P R : Law A) (supp : ∀ w, 0 < P.p w → 0 < R.p w)
    (different : P.p ≠ R.p) : 0 < divergence P.p R.p := by
  have one (w) (ne : P.p w ≠ R.p w) :
      P.p w - R.p w < P.p w * log (P.p w / R.p w) := by
    rcases (P.nonneg w).eq_or_lt with z | h
    · have k := (R.nonneg w).lt_of_ne (z ▸ ne)
      simpa [← z] using k
    have k := supp w h
    have neq : R.p w / P.p w ≠ 1 := fun e => ne ((div_eq_one_iff_eq h.ne').mp e).symm
    have t := mul_lt_mul_of_pos_right (log_lt_sub_one_of_pos (div_pos k h) neq) h
    rw [log_div k.ne' h.ne', sub_mul _ 1, div_mul_cancel₀ _ h.ne'] at t
    rw [log_div h.ne' k.ne']
    linarith
  obtain ⟨x, hx⟩ := Function.ne_iff.mp different
  have bound (w) (_ : w ∈ Finset.univ) :
      P.p w - R.p w ≤ P.p w * log (P.p w / R.p w) := by
    by_cases h : P.p w = R.p w
    · rw [h, sub_self]
      rcases (R.nonneg w).eq_or_lt with z | pos
      · simp [← z]
      rw [div_self pos.ne', log_one, mul_zero]
    exact (one w h).le
  have h := Finset.sum_lt_sum bound ⟨x, Finset.mem_univ _, one x hx⟩
  rwa [Finset.sum_sub_distrib, P.total, R.total, sub_self] at h

/-- A batch attains the exact floor only if it is independent with a
common marginal. Equal average frequencies permit no alternative minimizer. -/
theorem equality_iff (P : Law (Fin m → A)) (r q : Law A)
    (avg : Average P r) (qpos : ∀ a, 0 < q.p a) :
    divergence P.p (independent q m).p = m * divergence r.p q.p ↔
    P.p = (independent r m).p := by
  constructor
  · intro e
    rw [split_price _ _ _ avg qpos, add_eq_left] at e
    by_contra ne
    exact (residual_pos _ _ (fun w h => Finset.prod_pos (s := Finset.univ)
      fun i _ => support avg w h i) ne).ne' e
  · intro e
    rw [e, attained _ _ m qpos]

end Distinctions.Observer.SustainEcho.Supply
