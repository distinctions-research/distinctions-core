module

public import Five
public import SharpUpper

@[expose] public section

/-!
# Exact first-order asymptotic of the first transition

Here `m = 2q + 1`. The entropy estimate and the symmetric witness squeeze
`m * (2 - critical q)`. Normalizing both estimates by `2q` isolates the
logarithmic correction in the witness, which is lower order.
-/

open Filter Topology
namespace Distinctions

/-- The first-transition gap has leading coefficient `1 / log 2` in units of `1/m`. -/
theorem critical_first_order :
    Tendsto (fun q : ℕ => (2*(q:ℝ)+1)*(2-critical q)) atTop (𝓝 (1/Real.log 2)) := by
  let t := fun q : ℕ => 2*(q:ℝ)
  let L := Real.log 2
  have hL : L ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have ht : Tendsto t atTop atTop := by
    apply tendsto_atTop_mono (f:=fun q : ℕ => (q:ℝ)) _ tendsto_natCast_atTop_atTop
    intro q
    dsimp [t]
    linarith [Nat.cast_nonneg (α:=ℝ) q]
  have hpos (q : ℕ) (hq : 1 ≤ q) : 0 < t q := by
    have hq' : 0 < q := hq
    unfold t
    positivity
  have hnum : Tendsto (fun q => 1 + 1/t q) atTop (𝓝 1) := by
    simpa using (ht.const_div_atTop 1).const_add 1
  have hlog : Tendsto (fun q => Real.log (t q) / t q) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hlo : Tendsto (fun q => 2*(Real.log (t q)/t q)+L+(1-L)/t q) atTop (𝓝 L) := by
    simpa using ((hlog.const_mul 2).add_const L).add (ht.const_div_atTop (1-L))
  have hhi : Tendsto (fun q => L+(L-1)/t q) atTop (𝓝 L) := by
    simpa using (ht.const_div_atTop (L-1)).const_add L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hnum.div hlo hL) (hnum.div hhi hL) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with q hq
    have hp := hpos q hq
    have h1 : 1 + 1/t q = (t q+1)/t q := by field_simp
    have h2 : 2*(Real.log (t q)/t q)+L+(1-L)/t q =
        (2*Real.log (t q)+(t q-1)*L+1)/t q := by field_simp; ring
    rw [Pi.div_apply, h1, h2, div_div_div_cancel_right₀ hp.ne', ← mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp [t, L]
    linarith only [critical_log_bound q hq]
  · filter_upwards [eventually_ge_atTop 1] with q hq
    have hp := hpos q hq
    have h1 : 1 + 1/t q = (t q+1)/t q := by field_simp
    have h2 : L+(L-1)/t q = ((t q+1)*L-1)/t q := by field_simp; ring
    rw [Pi.div_apply, h1, h2, div_div_div_cancel_right₀ hp.ne', ← mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp [t, L]
    linarith only [critical_entropy_lower q hq]

end Distinctions
