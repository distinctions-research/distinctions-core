module

public import Distinctions.Observer.FirstPackingGolden

@[expose] public section

/-!
# Choosing the observation date

The overlap bound concerns a single date, with no relation between
the selected pure vectors at different dates. At positive error
choose the last date before the packing denominator exceeds five.
At zero error use the entire horizon.
-/

noncomputable section
namespace Distinctions.Observer.FirstPacking

open Matrix Real

variable {T D : ℕ} {d ε : ℝ}

/-- The four first-replacement error tests supply the scale d. The
finite vector family may be chosen separately at each usable date. -/
def Tested (I : Type) [Fintype I] (T : ℕ) (d : ℝ) : Prop :=
  ∀ N : ℕ, 5 ≤ N → N ≤ T →
    ∃ p : ℕ → I → ℂ, (∀ i < N, star (p i) ⬝ᵥ p i = (1:ℂ)) ∧
      ∀ i < N, ∀ j < N, arc i ≤ 1/4 → arc j ≤ 1/4 → i ≠ j →
        ‖star (p i) ⬝ᵥ p j‖ * |sin (π * (phase N i - phase N j))| ≤ 277*d

theorem cutoff (hd : 0 < d) (hD : 1 ≤ D)
    (h : ∀ N : ℕ, 5 ≤ N → N ≤ T →
      ((N / 5 : ℕ) : ℝ) / (1 + 4 * (840 * (N : ℝ) * d)^2) ≤ D) :
    min (T:ℝ) (1/(840*d)) ≤ 30*D := by
  let x := min (T:ℝ) (1/(840*d))
  let N := ⌊x⌋₊
  have hfloor : (N:ℝ) ≤ x := Nat.floor_le (by unfold x; positivity)
  have hnext : x < (N:ℝ)+1 := Nat.lt_floor_add_one x
  have hn : N ≤ T := Nat.cast_le.mp (hfloor.trans (min_le_left _ _))
  have hu : 840*(N:ℝ)*d ≤ 1 := by
    have hc := (le_div_iff₀ (by positivity : (0:ℝ) < 840*d)).mp
      (hfloor.trans (min_le_right _ _))
    linarith only [hc]
  have hc : ((N / 5 : ℕ) : ℝ) ≤ (D:ℝ)*5 := by
    by_cases hl : 5 ≤ N
    · apply le_trans ((div_le_iff₀ (by positivity)).mp (h N hl hn))
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 840*N*d) hu 2
      linarith
    · rw [Nat.div_eq_of_lt (by omega),Nat.cast_zero]
      positivity
  have hr : (N:ℝ) + 1 ≤ 5 * ((N / 5 : ℕ) : ℝ) + 5 := by
    exact_mod_cast (show N + 1 ≤ 5*(N/5)+5 by omega)
  have h₁ : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  exact hnext.le.trans (by linarith only [hr,hc,h₁])

variable {I : Type} [Fintype I] [Nonempty I]

/-- Linear growth up to a constant multiple of inverse root error.
The numerical constant is a consequence of the supplied overlap
estimate. No optimality of that constant is claimed. -/
theorem horizon (he : 0 < ε) (h : Tested I T (4 * √(56*ε))) :
    min (T:ℝ) (1 / √ε) / 756000 ≤ Fintype.card I := by
  let d : ℝ := 4 * √(56*ε)
  have hd : 0 < d := by unfold d; positivity
  have hc := cutoff (T := T) hd (Fintype.card_pos (α := I)) (by
    intro N hn ht
    obtain ⟨p,hp,h₀⟩ := h N hn ht
    exact golden p hp hd.le h₀)
  have hu : d ≤ 30*√ε := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold d
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt he.le]
    linarith
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 756000)).mpr
  rcases min_le_iff.mp hc with ht|hr
  · exact (min_le_left _ _).trans (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)])
  · apply (min_le_right _ _).trans
    apply (div_le_iff₀ (by positivity : 0 < √ε)).mpr
    have ha := (div_le_iff₀ (by positivity : (0:ℝ) < 840*d)).mp hr
    linarith only [ha,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (Fintype.card I))]

omit [Nonempty I] in
theorem exact_horizon (h : Tested I T 0) : T / 5 ≤ Fintype.card I := by
  by_cases hT : 5 ≤ T
  · obtain ⟨p,hp,h₀⟩ := h T hT le_rfl
    have hh := golden p hp le_rfl h₀
    simpa using hh
  · rw [Nat.div_eq_of_lt (by omega)]
    exact Nat.zero_le _

end Distinctions.Observer.FirstPacking
