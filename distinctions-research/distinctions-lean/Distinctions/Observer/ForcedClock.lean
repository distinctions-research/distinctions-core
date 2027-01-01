module

public import Distinctions.Observer.AgeRecord
public import Distinctions.Observer.VirtualTest
public import Distinctions.Observer.FirstHit

@[expose] public section

/-!
# A hidden age in a fixed task

Exact service at all positive ages forces a readable age record for at
least one label. A random retirement with finite phase count instead
gives an unavoidable mean loss. In both experiments the decoder is fixed
across ages. The second experiment allows errors.
-/

noncomputable section

namespace Distinctions.Observer.ForcedClock

open Finset VirtualTest AgeRecord Retirement
open scoped InnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- p counts labels. -/
def floorRisk (p : ℝ) : ℝ := (p - 1 - √(p + 1)) ^ 2 / (2 * p ^ 2)

theorem floor_pos {p : ℝ} (h : 3 < p) : 0 < floorRisk p := by
  have ha : 0 < p - 1 - √(p+1) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ p+1 by linarith), Real.sqrt_nonneg (p+1),
      mul_pos (sub_pos.mpr h) (show 0 < p by linarith)]
  unfold floorRisk
  positivity

/-- Output geometry at the virtual age zero. -/
structure Test (p : ℝ) (z g : ι → E) : Prop where
  count : p = Fintype.card ι
  many : 3 < p
  unit : ∀ i, ‖z i‖ = 1
  common : p * (p-1) ≤ ‖∑ i, z i‖ ^ 2
  projected : ∀ i, ⟪g i, z i⟫_ℝ = ‖g i‖ ^ 2
  overlap : HalfOverlap g

variable {p : ℝ} {z g : ι → E}

/-- A common isometric decoder preserves the required column sum when the
label-dependent increments cancel and the common amplitude has the indicated
length. No pairwise symmetry of the increments is needed. -/
theorem balanced_input {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (D : Y →ₗᵢ[ℝ] E) (x : Y) (w : ι → Y) (hp : p = Fintype.card ι)
    (hx : p * ‖x‖ ^ 2 = p - 1) (hw : ∑ i, w i = 0)
    (he : ∀ i, z i = D (x + w i)) : ‖∑ i, z i‖ ^ 2 = p * (p-1) := by
  simp only [he, ← map_sum, sum_add_distrib, hw, add_zero, sum_const, card_univ,
    D.norm_map, ← Nat.cast_smul_eq_nsmul ℝ, ← hp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  linarith only [congrArg (fun t => p * t) hx]

theorem mean_bound (h : Test p z g) : floorRisk p ≤ risk p z g := by
  have hp : 0 < p := lt_trans (by norm_num) h.many
  rw [floorRisk, risk, div_le_div_iff₀ (by positivity) hp]
  have hb := error_bound z g h.count h.many.le h.unit h.common h.projected h.overlap
  linarith only [mul_le_mul_of_nonneg_right hb hp.le]

theorem some_label (h : Test p z g) : ∃ i, floorRisk p ≤ ‖z i - g i‖ ^ 2 := by
  have hp : 0 < p := lt_trans (by norm_num) h.many
  have hn : 0 < Fintype.card ι := by rw [h.count] at hp; exact_mod_cast hp
  haveI := Fintype.card_pos_iff.mp hn
  by_contra! ht
  have hlt := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => ht i)
  rw [sum_const, card_univ, nsmul_eq_mul, ← h.count] at hlt
  have hb := (le_div_iff₀ hp).mp (mean_bound h)
  linarith

section Exact

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
variable {A : ι → X →ₗᵢ[𝕜] X} {x : X} {L : ι → Submodule 𝕜 X} {N : ℕ}

/-- A final isometry taking good inputs into the target subspace transfers
the output error bound back to the launch. Surjectivity is unnecessary. -/
theorem pullback (D : X → E) (hD : Isometry D) {M : Submodule ℝ E}
    [M.HasOrthogonalProjection] {S : Submodule 𝕜 X} (hS : ∀ y ∈ S, D y ∈ M) (x : X) :
    ‖D x - (M.orthogonalProjection (D x) : E)‖ ^ 2 ≤ virtualFailure S x := by
  rw [← virtualFailure_eq, virtualFailure, virtualFailure]
  refine pow_le_pow_left₀ Metric.infDist_nonneg ?_ 2
  apply (Metric.le_infDist ⟨0, S.zero_mem⟩).mpr
  intro y hy
  rw [← hD.dist_eq]
  exact Metric.infDist_le_dist_of_mem (hS y hy)

/-- One label has a single readout working at every positive age.
The readout may depend on the label. -/
theorem forced_clock (h : Test p z g) (hx : ‖x‖ = 1)
    (hpass : ∀ i, Passes (A i) x (L i) N)
    (herr : ∀ i, ‖z i - g i‖ ^ 2 ≤ virtualFailure (L i) x) :
    ∃ i, ∃ u : Fin N → X, Orthonormal 𝕜 u ∧
      (∀ j, floorRisk p ≤ ‖⟪u j, (A i ^ (j.val + 1)) x⟫_𝕜‖ ^ 2) ∧
      (∀ j k, j < k → ⟪u j, (A i ^ (k.val + 1)) x⟫_𝕜 = 0) ∧
      (∀ j : Fin N, ∑ k, ‖⟪u k, (A i ^ (j.val + 1)) x⟫_𝕜‖ ^ 2 = 1) := by
  obtain ⟨i, hi⟩ := some_label h
  have hb := hi.trans (herr i)
  obtain ⟨u, hu, ha, hz, hn⟩ := age_readout (hpass i) ((floor_pos h.many).trans_le hb)
  exact ⟨i, u, hu, fun j => hb.trans (ha j), hz, by simpa [hx] using hn⟩

theorem width [FiniteDimensional 𝕜 X] (h : Test p z g)
    (hpass : ∀ i, Passes (A i) x (L i) N)
    (herr : ∀ i, ‖z i - g i‖ ^ 2 ≤ virtualFailure (L i) x) :
    N+1 ≤ Module.finrank 𝕜 X := by
  obtain ⟨i, hi⟩ := some_label h
  exact dimension_bound (hpass i) ((floor_pos h.many).trans_le (hi.trans (herr i)))

/-- A positive stopping law already exposes a failure in the first D ages,
where D is the apparatus dimension. The weights need not be normalized.
This finite prefix avoids any summability assumption on the remaining tail. -/
theorem prefix_loss [FiniteDimensional 𝕜 X] (h : Test p z g)
    (A : ι → X →ₗᵢ[𝕜] X) (herr : ∀ i, ‖z i - g i‖ ^ 2 ≤ virtualFailure (L i) x)
    (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) :
    ∃ i, 0 < ∑ n ∈ range (Module.finrank 𝕜 X),
      w n * virtualFailure (L i) ((A i ^ (n+1)) x) := by
  by_contra! hn
  have hp (i : ι) : Passes (A i) x (L i) (Module.finrank 𝕜 X) := by
    rintro (_ | n) hk hm
    · omega
    let y := (A i ^ (n+1)) x
    have hb := single_le_sum
      (f := fun j => w j * virtualFailure (L i) ((A i ^ (j+1)) x))
      (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (mem_range.mpr hm)
    have hz : virtualFailure (L i) y = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (hb.trans (hn i)) (hw n)) (sq_nonneg _)
    rw [virtualFailure_eq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hz
    exact Submodule.orthogonalProjection_eq_self_iff.mp hz.symm
  exact (Nat.not_succ_le_self _) (width h hp herr)

/-- Derive the positive stopping weights from the supplier's missed and
accepted outputs. The waiting dynamics are separate from the apparatus
and the resulting first-hit weights enter as an incoherent mixture. -/
theorem first_hit_obstruction [FiniteDimensional 𝕜 X] (h : Test p z g)
    (A : ι → X →ₗᵢ[𝕜] X) (herr : ∀ i, ‖z i - g i‖ ^ 2 ≤ virtualFailure (L i) x)
    {U V I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype I]
    (C : U →ₗ[ℂ] U) (B : U →ₗ[ℂ] V) (a : I → ℂ) (v : I → U)
    (hb : FirstHit.Conserves C B) (hv : ∀ i, C (v i) = a i • v i)
    (ho : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0)
    (hc : ∀ y, y ≠ 0 → 0 < (⟪y, C y⟫_ℂ).re)
    {m : ℕ} (hm : 0 < FirstHit.mass C B (∑ i, v i) m) :
    ∃ i, 0 < ∑ n ∈ range (Module.finrank 𝕜 X),
      FirstHit.mass C B (∑ j, v j) n * virtualFailure (L i) ((A i ^ (n+1)) x) :=
  prefix_loss h A herr _ (FirstHit.all_ages C B a v hb hv ho hc hm)

end Exact

/-- The same test supplies the missing zero-age input for an unread
geometric retirement. Each bad amplitude has a finite phase expansion.
No relation between the phases of different labels is required. -/
theorem unread_loss {J Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (h : Test p z g) (s : ι → Finset J) (a : ι → J → ℂ) (c : ι → J → Y)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) {d : ℕ} (hd : 0 < d)
    (hs : ∀ i, (s i).card ≤ d) (ha : ∀ i, ∀ j ∈ s i, ‖a i j‖ = 1)
    (he : ∀ i, ‖z i - g i‖ ≤ ‖packet (s i) (a i) (c i) 0‖) :
    floorRisk p * ((1 - q) * q ^ (d - 1) / (1 - q ^ d)) ≤
      ∑ i, (1/p) * meanLoss q (packet (s i) (a i) (c i)) := by
  have hp : 0 < p := lt_trans (by norm_num) h.many
  apply weighted_lower_bound univ (fun _ => 1/p) s a c hq hq1 hd
    (fun _ _ => by positivity) (fun i _ => hs i) (fun i _ => ha i)
  refine (mean_bound h).trans ?_
  unfold risk
  rw [div_eq_inv_mul, one_div, Finset.mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (he i) 2) (by positivity)

end Distinctions.Observer.ForcedClock
