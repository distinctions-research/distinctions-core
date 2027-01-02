module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Finite sums in a real Hilbert space. The application is the
real Hilbert space of Hermitian matrices with the relevant trace convention. -/
namespace Honeycomb15
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- Orthogonal job insertions against one allowed observable. -/
theorem programOverlap (x : ι → E) (y : E) {D L : ℝ}
    (hL : 0 < L) (size : (Fintype.card ι : ℝ) = L)
    (orth : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ = 0)
    (purity : ∀ i, ‖x i‖ ^ 2 ≤ D / L^2) (test : ‖y‖ ≤ 1) :
    ⟪∑ i, x i, y⟫_ℝ ≤ Real.sqrt (D / L) := by
  have energy : ‖∑ i, x i‖ ^ 2 ≤ D / L := by
    calc
      _ = ∑ i, ‖x i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [inner_sum, Finset.sum_eq_single_of_mem i hi (fun j _ hj => orth i j (Ne.symm hj)),
          real_inner_self_eq_norm_sq]
      _ ≤ ∑ _i : ι, D / L^2 := Finset.sum_le_sum (fun i _ => purity i)
      _ = D / L := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, size]
        field_simp
  calc
    _ ≤ ‖⟪∑ i, x i, y⟫_ℝ‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖∑ i, x i‖ * ‖y‖ := norm_inner_le_norm _ _
    _ ≤ ‖∑ i, x i‖ := mul_le_of_le_one_right (norm_nonneg _) test
    _ ≤ _ := Real.le_sqrt_of_sq_le energy

/-- If three tracial Pauli tests expand the Bell score, exact
recovery needs at least L program states in Hilbert dimension. -/
theorem jobBound (x : Fin 3 → ι → E) (y : Fin 3 → E) {D L F : ℝ}
    (hL : 0 < L) (size : (Fintype.card ι : ℝ) = L)
    (orth : ∀ a i j, i ≠ j → ⟪x a i, x a j⟫_ℝ = 0)
    (purity : ∀ a i, ‖x a i‖ ^ 2 ≤ D / L^2)
    (test : ∀ a, ‖y a‖ ≤ 1)
    (bell : 4*F = 1 + ∑ a, ⟪∑ i, x a i, y a⟫_ℝ) :
    F ≤ (1 + 3*Real.sqrt (D/L))/4 ∧ (F = 1 → L ≤ D) := by
  have bd := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => programOverlap (x a) (y a) hL size (orth a) (purity a) (test a))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at bd
  norm_num at bd
  refine ⟨by linarith only [bell, bd], ?_⟩
  intro perfect
  have lo : 1 ≤ Real.sqrt (D / L) := by linarith only [bell, bd, perfect]
  have pos : 0 < D/L := Real.sqrt_pos.mp (by linarith only [lo])
  have one : 1 ≤ D/L := by
    nlinarith only [lo, Real.sq_sqrt pos.le]
  exact (one_le_div hL).mp one

/-- A projection measurement j, target b j in its range, candidate x. -/
def loss (A : ι → E →ₗ[ℝ] E) (b : ι → E) (r : ι → ℝ) (x : E) : ℝ :=
  ∑ j, r j * ‖A j x - b j‖ ^ 2

/-- Completion of squares for a solved weighted normal equation.
No invertibility assumption, so disabled workers are allowed. -/
theorem residual (A : ι → E →ₗ[ℝ] E) (b : ι → E) (r : ι → ℝ)
    (proj : ∀ j x y, ⟪A j x, A j y⟫_ℝ = ⟪x, A j y⟫_ℝ)
    (target : ∀ j, A j (b j) = b j)
    (x : E) (normal : (∑ j, r j • A j x) = ∑ j, r j • b j) (y : E) :
    loss A b r y = (∑ j, r j * ‖b j‖ ^ 2) -
      ⟪x, ∑ j, r j • b j⟫_ℝ + ∑ j, r j * ‖A j (y - x)‖ ^ 2 := by
  have addzero : (2:ℝ) * ⟪y, ∑ j, r j • A j x⟫_ℝ -
      2 * ⟪y, ∑ j, r j • b j⟫_ℝ = 0 := by rw [normal, sub_self]
  conv_rhs => rw [← normal]
  rw [← sub_zero (loss A b r y), ← addzero]
  simp only [loss, inner_sum, real_inner_smul_right, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  have t : ⟪A j y, b j⟫_ℝ = ⟪y, b j⟫_ℝ := by
    simpa only [target j] using proj j y (b j)
  have u : ‖A j x‖^2 = ⟪x,A j x⟫_ℝ := by rw [← real_inner_self_eq_norm_sq, proj]
  rw [map_sub, norm_sub_sq_real, norm_sub_sq_real, proj, t, u]
  ring

/-- The solved candidate really minimizes the objective over all y. -/
theorem solvedMinimum (A : ι → E →ₗ[ℝ] E) (b : ι → E) (r : ι → ℝ)
    (rates : ∀ j, 0 ≤ r j)
    (proj : ∀ j x y, ⟪A j x, A j y⟫_ℝ = ⟪x, A j y⟫_ℝ)
    (target : ∀ j, A j (b j) = b j)
    (x : E) (normal : (∑ j, r j • A j x) = ∑ j, r j • b j) (y : E) :
    loss A b r x ≤ loss A b r y := by
  rw [residual A b r proj target x normal x, residual A b r proj target x normal y]
  apply add_le_add_right
  simp only [sub_self, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Finset.sum_const_zero]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (rates j) (sq_nonneg _))

/-- Applying the variational argument to one worker proves its exact
contribution to the rate after immediate repeats are discarded.
This permits a zero rate for the tested worker. -/
theorem excludingRepeat [DecidableEq ι]
    (A : ι → E →ₗ[ℝ] E) (p : ι → E) (r : ι → ℝ)
    (rates : ∀ j, 0 ≤ r j)
    (proj : ∀ j x y, ⟪A j x, A j y⟫_ℝ = ⟪x, A j y⟫_ℝ)
    (i : ι) (unit : ‖p i‖ = 1) (own : A i (p i) = p i)
    (u : E) (solve : (∑ j, r j • A j u) = p i) :
    let b := fun j : ι => if j = i then p i else 0
    loss A b r (r i • u) = r i * (1 - r i * ⟪p i, u⟫_ℝ) ∧
      ∀ y, r i * (1 - r i * ⟪p i, u⟫_ℝ) ≤ loss A b r y := by
  intro b
  have target : ∀ j, A j (b j) = b j := by
    intro j
    by_cases h : j = i
    · subst j
      simpa only [b, ite_true] using own
    · simp [b,h]
  have s : (∑ j, r j • b j) = r i • p i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj => by simp [b,hj])]
    simp [b]
  have normal : (∑ j, r j • A j (r i • u)) = ∑ j, r j • b j := by
    rw [s]
    calc
      _ = r i • ∑ j, r j • A j u := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [map_smul, smul_comm]
      _ = _ := by rw [solve]
  have cost : (∑ j, r j * ‖b j‖ ^ 2) = r i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj => by simp [b,hj])]
    simp [b,unit]
  have eq : loss A b r (r i • u) = r i * (1 - r i * ⟪p i, u⟫_ℝ) := by
    rw [residual A b r proj target _ normal, cost, s, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm]
    simp
    ring
  refine ⟨eq, ?_⟩
  intro y
  rw [← eq]
  exact solvedMinimum A b r rates proj target _ normal y

#print axioms excludingRepeat
#print axioms programOverlap
#print axioms jobBound
#print axioms residual
#print axioms solvedMinimum
end Honeycomb15
