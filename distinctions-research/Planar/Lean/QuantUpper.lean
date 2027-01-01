import Upper

/-!
# An inverse-size lower bound for the gap from exponent two

The comparison frame has one copy of (1,0) and q copies of each of
(b, ±√(1-b²)). Set t = 2q and b² = (t-1)/(2t). This is a tight frame
at exponent two. Tangent bounds for log and exp keep the comparison
strictly favorable down to exponent 2 - 1/(2t).
-/

namespace Distinctions

/-- Energy of two repeated clusters with a singleton on the bisector. -/
theorem symmetric_configuration (q : ℕ) (p a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b^2 = (1-a)/2) :
    ∃ x y : Fin (2*q+1) → ℝ, (∀ i, (x i)^2 + (y i)^2 = 1) ∧
      E q p x y = 2*(q:ℝ)^2 + 1 + 2*(q:ℝ)^2 * (a ^ p) + 4*(q:ℝ) * (b ^ p) := by
  let c := Real.sqrt ((1+a)/2)
  have hc : c^2 = (1+a)/2 := Real.sq_sqrt (by positivity)
  have plus : b*b + c*c = 1 := by nlinarith only [hab,hc]
  have minus : b*b - c*c = -a := by nlinarith only [hab,hc]
  let u : Unit ⊕ (Fin q ⊕ Fin q) → ℝ := Sum.elim (fun _ => 1) (fun _ => b)
  let v : Unit ⊕ (Fin q ⊕ Fin q) → ℝ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => c) (fun _ => -c))
  refine realize_configuration q p _ u v ?_ ?_ ?_
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  · rintro (i | (i | i)) <;> simp [u, v] <;> nlinarith only [hab,hc]
  · simp [u,v,plus, ← sub_eq_add_neg, minus, abs_of_nonneg ha, abs_of_nonneg hb, Real.one_rpow]
    ring

private theorem power_loss {x d K : ℝ} (hx : 0 < x) (hk : 0 < K)
    (h : 1 < K * (1 + Real.log x * d)) :
    x ^ ((2:ℝ) - d) < x^2 * K := by
  rw [Real.rpow_sub hx, Real.rpow_two, Real.rpow_def_of_pos hx, div_eq_mul_inv]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr
  exact h.trans_le (mul_le_mul_of_nonneg_left
    (by rw [add_comm]; exact Real.add_one_le_exp _) hk.le)

/-- A finite comparison on real t ≥ 2. Each absolute overlap is either 1,
1/t or √((t-1)/(2t)). -/
theorem symmetric_bound (t : ℝ) (ht : 2 ≤ t) :
    t^2 * ((1/t) ^ ((2:ℝ) - 1/(2*t))) +
        4*t * ((Real.sqrt ((t-1)/(2*t))) ^ ((2:ℝ) - 1/(2*t))) < 2*t := by
  have h0 : 0 < t := by linarith
  have h1 : 0 < t-1 := by linarith
  have h2 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (x:=2) (by norm_num) (by norm_num)
    linarith
  have hlog : Real.log t < t/2 := by
    have hl := Real.log_le_sub_one_of_pos (x:=t/2) (by positivity)
    rw [Real.log_div h0.ne' (by norm_num)] at hl
    linarith
  have ha : t^2 * ((1/t) ^ ((2:ℝ) - 1/(2*t))) < 4/3 := by
    have h : 1 < (4/3:ℝ) * (1 + Real.log (1/t) * (1/(2*t))) := by
      rw [one_div, Real.log_inv]
      field_simp
      apply (lt_div_iff₀ (by positivity)).mpr
      linarith
    have g := power_loss (x:=1/t) (by positivity) (by norm_num) h
    refine (mul_lt_mul_of_pos_left g (sq_pos_of_pos h0)).trans_eq ?_
    field_simp
    ring
  have hb : 4*t * ((Real.sqrt ((t-1)/(2*t))) ^ ((2:ℝ) - 1/(2*t))) <
      2*(t-1) + 2/3 := by
    have hs : 0 < (t-1)/(2*t) := by positivity
    have hl : Real.log (Real.sqrt ((t-1)/(2*t))) > -(t / (2 * (t-1))) := by
      have hlog' := Real.log_le_sub_one_of_pos (x:=t/(t-1)) (by positivity)
      rw [Real.log_div h0.ne' h1.ne'] at hlog'
      rw [Real.log_sqrt hs.le, Real.log_div h1.ne' (by positivity),
        Real.log_mul (by norm_num) h0.ne']
      rw [show t/(2*(t-1)) = (t/(t-1))/2 by field_simp; ring_nf; simp]
      linarith
    let K := 1 + 1/(3*(t-1))
    have hk : 0 < K := by unfold K; positivity
    have h : 1 < K * (1 + Real.log (Real.sqrt ((t-1)/(2*t))) * (1/(2*t))) := by
      have g : 1 ≤ K * (1 + -(t / (2 * (t-1))) * (1/(2*t))) := by
        unfold K
        field_simp
        apply (le_div_iff₀ (by positivity)).mpr
        nlinarith only [mul_nonneg h0.le (sub_nonneg.mpr ht)]
      refine lt_of_le_of_lt g (mul_lt_mul_of_pos_left ?_ hk)
      exact add_lt_add_left (mul_lt_mul_of_pos_right hl (by positivity : 0 < 1/(2*t))) _
    have g := power_loss (Real.sqrt_pos.mpr hs) hk h
    refine (mul_lt_mul_of_pos_left g (by positivity : 0 < 4*t)).trans_eq ?_
    rw [Real.sq_sqrt hs.le]
    unfold K
    field_simp
    ring
  linarith

theorem critical_le_two_sub (q : ℕ) (hq : 1 ≤ q) :
    critical q ≤ 2 - 1/(4*(q:ℝ)) := by
  let t : ℝ := 2*q
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have ht : 2 ≤ t := by unfold t; linarith
  have h0 : 0 < t := by linarith
  have h1 : 0 < t-1 := by linarith
  have hb : 0 < (t-1)/(2*t) := by positivity
  let p := (2:ℝ) - 1/(2*t)
  have hp : 0 < p := by
    unfold p
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity : 0 < 2*t)).mpr
    linarith
  obtain ⟨x,y,hu,he⟩ := symmetric_configuration q p (1/t) (Real.sqrt ((t-1)/(2*t)))
    (by positivity) (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hb.le]; field_simp; ring_nf; simp)
  have hlt : E q p x y < (q:ℝ)^2 + (q+1:ℝ)^2 := by
    have h := symmetric_bound t ht
    rw [he]
    unfold p t at *
    linarith only [h]
  rw [show (4*(q:ℝ)) = 2*t by unfold t; ring]
  apply csSup_le
  · exact ⟨0, fun _ hpos hneg => False.elim (not_lt_of_ge hpos.le hneg)⟩
  · intro b h
    exact le_of_not_gt fun hgt => not_le_of_gt hlt (h p hp hgt x y hu)

end Distinctions
