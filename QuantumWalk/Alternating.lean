module

public import Distance

@[expose] public section

/-!
# Parity classes and translation of the launch

Multiplication by an odd permutation pairs the parity classes. When all
permutations are even, including on zero or one letter, the reference law
on the even class coincides with the uniform law on the entire group.
-/

open Equiv Equiv.Perm Finset

noncomputable section
namespace ShuffleWalk

section Parity

variable (A : Type*) [Fintype A] [DecidableEq A]

def evenSet : Finset (Perm A) := univ.filter fun g => sign g = 1

/-- The uniform probability on the even subgroup, extended by zero. -/
def evenUniform (g : Perm A) : ℝ :=
  if sign g = 1 then 1 / ((evenSet A).card : ℝ) else 0

theorem evenSet_pos : 0 < (evenSet A).card :=
  Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨mem_univ _, sign_one⟩⟩

theorem evenUniform_sum : ∑ g, evenUniform A g = 1 := by
  unfold evenUniform
  rw [← Finset.sum_filter (fun g : Perm A => sign g = 1)
    (fun _ => 1 / ((evenSet A).card : ℝ))]
  change ∑ _g ∈ evenSet A, 1 / ((evenSet A).card : ℝ) = 1
  have h : ((evenSet A).card : ℝ) ≠ 0 := by exact_mod_cast (evenSet_pos A).ne'
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self h]

theorem evenUniform_nonneg (g : Perm A) : 0 ≤ evenUniform A g := by
  unfold evenUniform
  split
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

/-- The two parity classes have equal size whenever an odd permutation exists. -/
theorem twice_evenSet_card (a : Perm A) (ha : sign a = -1) :
    2 * (evenSet A).card = Fintype.card (Perm A) := by
  let w (g : Perm A) : ℕ := if sign g = 1 then 1 else 0
  have hc : ∑ g : Perm A, w g = (evenSet A).card := by
    simpa only [w, evenSet, Nat.cast_id] using
      (Finset.sum_boole (R := ℕ) (fun g : Perm A => sign g = 1) univ)
  have pair (g : Perm A) : w g + w (a * g) = 1 := by
    have hn : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or (sign g) with h | h <;> simp [w, Perm.sign_mul, ha, h, hn]
  have shift : ∑ g : Perm A, w (a * g) = ∑ g : Perm A, w g :=
    Equiv.sum_comp (Equiv.mulLeft a) w
  rw [two_mul, ← hc]
  conv_lhs => rhs; rw [← shift]
  rw [← Finset.sum_add_distrib]
  simp_rw [pair]
  simp

theorem evenUniform_subsingleton [Subsingleton A] (g : Perm A) :
    evenUniform A g = uniform (Perm A) g := by
  have hall (p : Perm A) : sign p = 1 := by
    have hp : p = 1 := Equiv.ext (fun _ => Subsingleton.elim _ _)
    rw [hp, Perm.sign_one]
  have h : evenSet A = univ := by ext p; simp [evenSet, hall]
  simp [evenUniform, uniform, h, hall]

theorem perm_card_le_twice_evenSet : Fintype.card (Perm A) ≤ 2 * (evenSet A).card := by
  by_cases hall : ∀ g : Perm A, sign g = 1
  · have h : evenSet A = univ := by ext g; simp [evenSet, hall]
    rw [h, card_univ]
    omega
  · obtain ⟨a, ha⟩ := not_forall.mp hall
    exact (twice_evenSet_card A a ((Int.units_eq_one_or (sign a)).resolve_left ha)).symm.le

theorem evenUniform_le (g : Perm A) : evenUniform A g ≤ 2 * uniform (Perm A) g := by
  unfold evenUniform
  split
  · have hp : (0 : ℝ) < (evenSet A).card := by exact_mod_cast evenSet_pos A
    have ht : (0 : ℝ) < Fintype.card (Perm A) := by exact_mod_cast Fintype.card_pos
    rw [uniform, mul_one_div, div_le_div_iff₀ hp ht, one_mul]
    exact_mod_cast perm_card_le_twice_evenSet A
  · exact mul_nonneg (by norm_num) (uniform_nonneg _ _)

/-- A translated even reference is uniform on the parity class of the start. -/
theorem evenUniform_coset (a g : Perm A) :
    evenUniform A (a⁻¹ * g) =
      if sign g = sign a then 1 / ((evenSet A).card : ℝ) else 0 := by
  have h : sign (a⁻¹ * g) = 1 ↔ sign g = sign a := by
    rw [map_mul, map_inv, inv_mul_eq_one]
    exact eq_comm
  simp only [evenUniform, h]

end Parity

section Translation

variable {G : Type*} [Fintype G] [Group G]

theorem tv_translate (p q : G → ℝ) (a : G) :
    tv (fun g => p (a⁻¹ * g)) (fun g => q (a⁻¹ * g)) = tv p q := by
  unfold tv
  exact congrArg (fun z : ℝ => z / 2)
    (Equiv.sum_comp (Equiv.mulLeft a⁻¹) (fun g => |p g - q g|))

theorem tv_from [DecidableEq G] (f : G → ℝ) (t : ℝ) (q : G → ℝ) (a : G) :
    tv (fun g => ‖evolution f t g a‖ ^ 2) (fun g => q (a⁻¹ * g)) =
      tv (fun g => ‖amp f t g‖ ^ 2) q := by
  simp_rw [amp_from]
  exact tv_translate (fun g => ‖amp f t g‖ ^ 2) q a

theorem tv_average_from [DecidableEq G] (f : G → ℝ) (T : ℝ) (q : G → ℝ) (a : G) :
    tv (fun g => (∫ t in (0 : ℝ)..T, ‖evolution f t g a‖ ^ 2) / T)
      (fun g => q (a⁻¹ * g)) = tv (avgProb f T) q := by
  simp_rw [amp_from]
  exact tv_translate (avgProb f T) q a

theorem tv_limit_from [DecidableEq G] (f : G → ℝ) (q : G → ℝ) (a : G) :
    tv (fun g => Filter.limUnder Filter.atTop (fun T : ℝ =>
        (∫ t in (0 : ℝ)..T, ‖evolution f t g a‖ ^ 2) / T))
      (fun g => q (a⁻¹ * g)) = tv (limitProb f) q := by
  simp_rw [amp_from]
  exact tv_translate (limitProb f) q a

end Translation

end ShuffleWalk
