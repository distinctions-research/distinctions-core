module

public import Distinctions.Capacity.Probe

@[expose] public section

/-!
# The symmetric basis has a different calibration test

Gravity Branch Note §1. A positive null vector v gives capacities
vᵢ². Their ratios are determined exactly when every real null vector
is proportional to v. This uses finite dimensionality to perturb v
in any kernel direction while staying positive. Connectivity alone
does not imply uniqueness for signed contacts.
-/
noncomputable section
namespace Distinctions.Capacity
open Finset Topology Filter

variable {ι : Type*} [Fintype ι] {L : ι → ι → ℝ} {v w : ι → ℝ}

def Null (L : ι → ι → ℝ) (v : ι → ℝ) := ∀ i, ∑ j, L i j * v j = 0
def volume (v : ι → ℝ) (i : ι) := (v i)^2

/-- The scalar response is reconstructed by conjugation. Each row
sums to zero, while multiplying by vᵢ² gives a symmetric stencil. -/
theorem Null.response (h : Null L v) (hp : Positive v) (hs : ∀ i j, L i j = L j i) :
    let T := fun i j => (v i)⁻¹ * (L i j * v j)
    (∀ i, ∑ j, T i j = 0) ∧ Balanced T (volume v) := by
  dsimp only
  refine ⟨fun i => by rw [← mul_sum,h i,mul_zero],
    fun i => sq_pos_of_pos (hp i),fun i j => ?_⟩
  rw [hs i j]
  unfold volume
  field_simp [(hp i).ne',(hp j).ne']
  ring

omit [Fintype ι] in
private theorem ratio_of_square (hv : Positive v) (hw : Positive w)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ i, volume w i = c * volume v i) :
    ∃ a : ℝ, ∀ i, w i = a * v i := by
  obtain ⟨c,hc,e⟩ := h
  refine ⟨Real.sqrt c,fun i => ?_⟩
  apply (sq_eq_sq₀ (hw i).le (mul_nonneg (Real.sqrt_nonneg _) (hv i).le)).mp
  rw [mul_pow,Real.sq_sqrt hc.le]
  exact e i

theorem Null.unique_volume_iff (h : Null L v) (hp : Positive v) :
    (∀ w, Null L w → Positive w → ∃ c : ℝ, 0 < c ∧ ∀ i, volume w i = c * volume v i) ↔
      ∀ w, Null L w → ∃ a : ℝ, ∀ i, w i = a * v i := by
  constructor
  · intro hu w hw
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < v i + t * w i := by
      refine Filter.eventually_all.mpr fun i => ?_
      have ht : Tendsto (fun t : ℝ => v i + t * w i) (𝓝[>] 0) (𝓝 (v i + 0 * w i)) :=
        tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _)
      exact ht.eventually_const_lt (by simpa using hp i)
    obtain ⟨t,ht,ht'⟩ := (eventually_mem_nhdsWithin.and he).exists
    have hn : t ≠ 0 := (show 0 < t from ht).ne'
    let u (i : ι) := v i + t * w i
    have hk : Null L u := by
      intro i
      simp only [u,mul_add,sum_add_distrib,h i,mul_left_comm (L i _) t,← mul_sum,hw i,
        mul_zero,add_zero]
    obtain ⟨a,ha⟩ := ratio_of_square hp (show Positive u from ht') (hu u hk ht')
    refine ⟨(a-1)/t,fun i => ?_⟩
    have hi := ha i
    unfold u at hi
    field_simp [hn]
    linarith
  · intro hu w hw hw'
    cases isEmpty_or_nonempty ι with
    | inl h₀ => exact ⟨1,one_pos,fun i => isEmptyElim i⟩
    | inr h₀ =>
      obtain ⟨i⟩ := h₀
      obtain ⟨a,ha⟩ := hu w hw
      have hn : a ≠ 0 := by
        intro hz
        exact (hw' i).ne' (by rw [ha,hz,zero_mul])
      exact ⟨a^2,sq_pos_of_ne_zero hn,fun j => by rw [volume,volume,ha,mul_pow]⟩


/-- A connected signed rank-one stencil with two positive null vectors
whose capacity profiles are not proportional. -/
theorem ambiguous_symmetric :
    ∃ (L : Fin 3 → Fin 3 → ℝ) (v w : Fin 3 → ℝ),
      (∀ i j, L i j = L j i) ∧ Connected (Active L) ∧
      Positive v ∧ Positive w ∧ Null L v ∧ Null L w ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ i, volume w i = c * volume v i := by
  let a (i : Fin 3) : ℝ := if i = 2 then -2 else 1
  let L (i j : Fin 3) := a i * a j
  let w (i : Fin 3) : ℝ := if i = 0 then 1 else if i = 1 then 3 else 2
  have hn (i : Fin 3) : a i ≠ 0 := by unfold a; split <;> norm_num
  have hn₀₂ : (0 : Fin 3) ≠ 2 := by decide
  have hn₁₂ : (1 : Fin 3) ≠ 2 := by decide
  have hn₂₁ : (2 : Fin 3) ≠ 1 := by decide
  refine ⟨L,fun _ => 1,w,fun _ _ => mul_comm _ _,fun i j =>
    Relation.ReflTransGen.single (mul_ne_zero (hn i) (hn j)),fun _ => zero_lt_one,?_,?_,?_,?_⟩
  · intro i; unfold w; split_ifs <;> norm_num
  · intro i
    simp only [L,mul_one,← mul_sum]
    norm_num [Fin.sum_univ_succ,hn₀₂,hn₁₂,hn₂₁,a]
  · intro i
    simp only [L,mul_assoc,← mul_sum]
    norm_num [Fin.sum_univ_succ,hn₀₂,hn₁₂,hn₂₁,a,w]
  · rintro ⟨c,_,h⟩
    have e₀ := h 0
    have e₁ := h 1
    norm_num [volume,w] at e₀ e₁
    linarith

end Distinctions.Capacity
