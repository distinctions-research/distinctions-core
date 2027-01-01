module

public import Distinctions.Comparison.Scaled

@[expose] public section

/-!
# Repeated changes of frame force reciprocity

For the list 1, x, …, xᴺ, the ratio of successive column weights would
be r = f(x⁻¹)/f(x). If r > 1, choose once and for all 1/r < s < 1.
The smaller-ball bound would imply a uniform upper bound on (rs)ᴺ.
No consistency of weights across lists is needed.
-/

namespace Distinctions.Comparison
variable {G : Type*} [Group G] {f : G → ℝ} {m : G}

private theorem Replacement.ratio_le (h : Replacement f m) (x : G) (hx : f x ≠ 0) :
    f x⁻¹ / f x ≤ 1 := by
  by_contra! hr
  let r := f x⁻¹ / f x
  have hr' : 1 < r := hr
  have hr0 : 0 < r := by linarith
  obtain ⟨s,h₁,hs'⟩ := exists_between (show 1/r < 1 by rw [div_lt_iff₀ hr0]; linarith)
  have hs : 0 < s := lt_trans (by positivity : (0:ℝ) < 1/r) h₁
  have hrs : 1 < r*s := by rw [mul_comm]; exact (div_lt_iff₀ hr0).mp h₁
  have hscale : 0 < (1-s)^2 * s := by have := sub_pos.mpr hs'; positivity
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/((1-s)^2 * s)) hrs
  let g : Fin (N+1) → G := fun i => x^i.val
  obtain ⟨d,b,hb,hd,hK⟩ := h.scaled g hs hs'
  have he (k : ℕ) (hk : k ≤ N) :
      d ⟨k,by omega⟩ = r^k * d 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      let i : Fin (N+1) := ⟨k,by omega⟩
      let j : Fin (N+1) := ⟨k+1,by omega⟩
      have hsym : f x * d j = f x⁻¹ * d i := by
        have ht := hK.symm i j
        change f ((x^k)⁻¹ * x^(k+1)) * d j = f ((x^(k+1))⁻¹ * x^k) * d i at ht
        rw [pow_succ,inv_mul_cancel_left,show (x^k*x)⁻¹*x^k = x⁻¹ by group] at ht
        exact ht
      have hdj : d j = r * d i := by
        unfold r
        rw [div_mul_eq_mul_div,eq_div_iff hx,mul_comm]
        exact hsym
      change d j = _
      rw [hdj,show d i = r^k * d 0 from ih (by omega),pow_succ]
      ring
  have h0 := (hd 0).1
  rw [Fintype.card_fin] at h0
  have hle := (hd ⟨N,by omega⟩).2
  rw [he N le_rfl] at hle
  have hh := (mul_le_mul_of_nonneg_left h0 (pow_nonneg hr0.le N)).trans hle
  have hbound : (r*s)^N * ((1-s)^2*s) * b ≤ b := by
    rw [mul_pow]
    rw [pow_succ] at hh
    exact (le_of_eq (by ring)).trans hh
  have hgt := mul_lt_mul_of_pos_right ((div_lt_iff₀ hscale).mp hN) hb
  rw [one_mul] at hgt
  exact (not_lt_of_ge hbound) hgt

/-- Reciprocity follows on the entire group. -/
theorem Replacement.reciprocal (h : Replacement f m) (x : G) : f x = f x⁻¹ := by
  let g : Fin 2 → G := fun i => x^i.val
  obtain ⟨d,b,hb,hd,hK⟩ := h.scaled g (s := 1/2) (by norm_num) (by norm_num)
  have hd' (i) : 0 < d i := lt_of_lt_of_le (by positivity) (hd i).1
  have hsym : f x * d 1 = f x⁻¹ * d 0 := by
    have ht := hK.symm 0 1
    simpa [kernel,g] using ht
  by_cases hx : f x = 0
  · rw [hx,zero_mul] at hsym
    exact hx.trans ((mul_eq_zero.mp hsym.symm).resolve_right (hd' 0).ne').symm
  have hx' : f x⁻¹ ≠ 0 := by
    intro he
    rw [he,zero_mul] at hsym
    exact hx ((mul_eq_zero.mp hsym).resolve_right (hd' 1).ne')
  have h₁ : d 1 / d 0 ≤ 1 := by
    rw [show d 1 / d 0 = f x⁻¹ / f x from
      (div_eq_div_iff (hd' 0).ne' hx).mpr (by rw [mul_comm];exact hsym)]
    exact h.ratio_le x hx
  have h₂ : d 0 / d 1 ≤ 1 := by
    rw [show d 0 / d 1 = f x / f x⁻¹ from
      (div_eq_div_iff (hd' 1).ne' hx').mpr (by rw [mul_comm];exact hsym.symm)]
    simpa only [inv_inv] using h.ratio_le x⁻¹ hx'
  have he : d 0 = d 1 := le_antisymm ((div_le_one (hd' 1)).mp h₂) ((div_le_one (hd' 0)).mp h₁)
  rw [he] at hsym
  exact mul_right_cancel₀ (hd' 1).ne' hsym

end Distinctions.Comparison
