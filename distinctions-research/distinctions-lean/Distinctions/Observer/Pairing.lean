module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Hidden pairings of maximally entangled letters

A pairing joins position `i` of the first register to position `π i` of the
second. We count the simultaneous solutions of two matching conditions.
A label may be chosen once per cycle of the relative permutation, including
each fixed point. This determines the overlap in the product basis.
-/

namespace Distinctions.Observer.Pairing

open Equiv Perm Finset

noncomputable section

variable {I D : Type} [Fintype I]

/-- Orbits including one-element cycles. -/
abbrev Cycles (τ : Perm I) := Quotient (SameCycle.setoid τ)

/-- Two matching conditions impose one constraint along each edge of a cycle. -/
private theorem constant_on_cycle (π σ : Perm I) (y : I → D) (hy : y ∘ π = y ∘ σ)
    {i j : I} (h : (π⁻¹ * σ).SameCycle i j) : y (π i) = y (π j) := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, Perm.mul_apply, Perm.apply_inv_self, ih]
    exact congrFun hy _

/-- After summing out the first register, label the relative cycles freely. -/
def matchingLabels (π σ : Perm I) :
    {y : I → D // y ∘ π = y ∘ σ} ≃ (Cycles (π⁻¹ * σ) → D) where
  toFun y := Quotient.lift (y.val ∘ π) (fun _ _ => constant_on_cycle π σ y.val y.property)
  invFun u := ⟨fun j => u (Quotient.mk _ (π⁻¹ j)), by
    funext i
    simp only [Function.comp_apply, Perm.inv_apply_self]
    apply congrArg u
    exact Quotient.sound ((SameCycle.refl (π⁻¹ * σ) i).apply_right)⟩
  left_inv y := by
    apply Subtype.ext
    funext j
    change y.val (π (π⁻¹ j)) = y.val j
    rw [Perm.apply_inv_self]
  right_inv u := by
    funext q
    induction q using Quotient.inductionOn with
    | _ i =>
      change u (Quotient.mk _ (π⁻¹ (π i))) = u (Quotient.mk _ i)
      rw [Perm.inv_apply_self]

variable [DecidableEq I]

/-- Number of positions wired to different partners. -/
def distance (π σ : Perm I) : ℕ := #{i | π i ≠ σ i}

theorem distance_symm (π σ : Perm I) : distance π σ = distance σ π := by
  simp only [distance, ne_comm]


/-- Every fixed point has weight two. Each other cycle has at least
two points of weight one. -/
theorem cycle_budget (π σ : Perm I) :
    2 * Nat.card (Cycles (π⁻¹ * σ)) + distance π σ ≤ 2 * Fintype.card I := by
  classical
  let τ : Perm I := π⁻¹ * σ
  let q : I → Cycles τ := Quotient.mk _
  let w : I → ℕ := fun i => if π i ≠ σ i then 1 else 2
  have hw (z : Cycles τ) : 2 ≤ ∑ i ∈ univ.filter (fun i => q i = z), w i := by
    induction z using Quotient.inductionOn with
    | _ i =>
      let s := univ.filter (fun j => q j = q i)
      have hi : i ∈ s := mem_filter.mpr ⟨mem_univ _, rfl⟩
      by_cases he : π i = σ i
      · have hh := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hi
        exact (show 2 ≤ w i by simp [w, he]).trans hh
      have hn : i ≠ τ i := by
        intro h
        exact he (by simpa [τ] using congrArg π h)
      have hj : τ i ∈ s := mem_filter.mpr
        ⟨mem_univ _, Quotient.sound ((SameCycle.refl τ i).apply_left)⟩
      have hs : {i, τ i} ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := w) hs
        (fun _ _ _ => Nat.zero_le _))
      rw [sum_pair hn]
      simp only [w]
      split_ifs <;> decide
  have h := sum_le_sum (s := univ) (fun z _ => hw z)
  rw [sum_const, card_univ, smul_eq_mul, mul_comm, sum_fiberwise] at h
  have he : (∑ i, w i) + distance π σ = 2 * Fintype.card I := by
    rw [distance, card_filter, ← sum_add_distrib]
    calc
      _ = ∑ _ : I, 2 := sum_congr rfl (fun i _ => by dsimp [w]; split_ifs <;> decide)
      _ = _ := by simp [mul_comm]
  rw [Nat.card_eq_fintype_card, ← he]
  exact Nat.add_le_add_right h _

variable [Fintype D] [DecidableEq D]

/-- Normalized Bell packet in the two product bases for a nonempty alphabet. -/
def bell (π : Perm I) (x y : I → D) : ℝ :=
  if x = y ∘ π then 1 / Real.sqrt ((Fintype.card D : ℝ) ^ Fintype.card I) else 0

/-- All Bell amplitudes in these bases are real. -/
def overlap (D : Type) [Fintype D] [DecidableEq D] (π σ : Perm I) : ℝ :=
  ∑ y : I → D, ∑ x : I → D, bell π x y * bell σ x y


variable (D : Type) [Fintype D] [DecidableEq D]

private theorem overlap_count (π σ : Perm I) :
    overlap D π σ = (#{y : I → D | y ∘ π = y ∘ σ} : ℝ) /
      (Fintype.card D : ℝ) ^ Fintype.card I := by
  rw [overlap, ← sum_boole, sum_div]
  refine sum_congr rfl (fun y _ => ?_)
  rw [sum_eq_single (y ∘ π)]
  · simp only [bell, if_true]
    split_ifs
    · rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), one_mul]
    · simp
  · intro x _ hx
    simp [bell, hx]
  · simp

/-- The overlap is one factor of the alphabet size per cycle,
divided by the number of input strings. -/
theorem overlap_eq (π σ : Perm I) :
    overlap D π σ = (Fintype.card D : ℝ) ^ Nat.card (Cycles (π⁻¹ * σ)) /
      (Fintype.card D : ℝ) ^ Fintype.card I := by
  classical
  rw [overlap_count, ← Fintype.card_subtype, Fintype.card_congr (matchingLabels π σ),
    Fintype.card_fun, Nat.card_eq_fintype_card, Nat.cast_pow]

variable [Nonempty D]

theorem overlap_self (π : Perm I) : overlap D π π = 1 := by
  have hd : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [overlap_count]
  simp [Fintype.card_fun, hd]

/-- Each mismatched position costs at least one alphabet factor
in the squared overlap. -/
theorem overlap_sq_le (π σ : Perm I) :
    overlap D π σ ^ 2 ≤ 1 / (Fintype.card D : ℝ) ^ distance π σ := by
  have hd : 1 ≤ (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos (α := D)
  rw [overlap_eq, div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← pow_mul, ← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ hd
  simpa only [mul_comm] using cycle_budget π σ


/-- A maximal separated subfamily covers the original family at radius `r`.
One such subfamily exists even when the original family is empty. -/
theorem separated_cover (s : Finset (Perm I)) (r : ℕ) :
    ∃ t : Finset (Perm I), t ⊆ s ∧
      (∀ π ∈ t, ∀ σ ∈ t, π ≠ σ → r + 1 ≤ distance π σ) ∧
      ∀ π ∈ s, ∃ σ ∈ t, distance π σ ≤ r := by
  classical
  let sep := fun t : Finset (Perm I) =>
    ∀ π ∈ t, ∀ σ ∈ t, π ≠ σ → r + 1 ≤ distance π σ
  let good := s.powerset.filter sep
  have he : ∅ ∈ good := by simp [good, sep]
  obtain ⟨t, ht, hmax⟩ := good.exists_maximal ⟨∅, he⟩
  have ht' : t ⊆ s := mem_powerset.mp (mem_filter.mp ht).1
  have hsep : sep t := (mem_filter.mp ht).2
  refine ⟨t, ht', hsep, ?_⟩
  intro π hπ
  by_contra hn
  have hfar (σ) (hσ : σ ∈ t) : r + 1 ≤ distance π σ :=
    Nat.lt_of_not_ge (fun h => hn ⟨σ, hσ, h⟩)
  have hp : π ∉ t := fun h => hn ⟨π, h, by simp [distance]⟩
  have hi : sep (insert π t) := by
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha₀ <;> rcases mem_insert.mp hb with rfl | hb₀
    · exact (hab rfl).elim
    · exact hfar b hb₀
    · rw [distance_symm]
      exact hfar a ha₀
    · exact hsep a ha₀ b hb₀ hab
  exact hmax (insert π t) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hπ ht'), hi⟩)
    (show t ⊂ insert π t from ⟨subset_insert _ _, fun h => hp (h (mem_insert_self _ _))⟩)

/-- Sum first over the second endpoint. Only the diagonal pairing can
contribute one to each row of the squared Gram matrix. -/
theorem overlap_sum_le {s : Finset (Perm I)} {k : ℕ}
    (hsep : ∀ π ∈ s, ∀ σ ∈ s, π ≠ σ → k ≤ distance π σ) :
    (∑ π ∈ s, ∑ σ ∈ s, overlap D π σ ^ 2) ≤
      (s.card : ℝ) * (1 + s.card * (1 / (Fintype.card D : ℝ) ^ k)) := by
  have hd : 1 ≤ (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos (α := D)
  let b := 1 / (Fintype.card D : ℝ) ^ k
  have hrow (π : Perm I) (hπ : π ∈ s) :
      (∑ σ ∈ s, overlap D π σ ^ 2) ≤ 1 + s.card * b := by
    calc
      _ ≤ ∑ σ ∈ s, ((if π = σ then 1 else 0) + b) := by
        refine sum_le_sum (fun σ hσ => ?_)
        by_cases h : π = σ
        · rw [if_pos h, h, overlap_self, one_pow]
          exact le_add_of_nonneg_right (by unfold b; positivity)
        rw [if_neg h, zero_add]
        exact (overlap_sq_le D π σ).trans
          (one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ hd (hsep π hπ σ hσ h)))
      _ = _ := by rw [sum_add_distrib]; simp [hπ]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hrow


/-- Basis labels for the complete pair of registers. -/
abbrev Registers (I D : Type) := (I → D) × (I → D)

/-- Matrix of a uniform mixture, a sum of outer products divided by
the number of possible pairings. -/
def density (s : Finset (Perm I)) (u v : Registers I D) : ℝ :=
  (∑ π ∈ s, bell π u.1 u.2 * bell π v.1 v.2) / s.card

/-- Trace of the square of the density matrix. -/
def purity (s : Finset (Perm I)) : ℝ :=
  ∑ u, ∑ v, density D s u v * density D s v u

omit [Nonempty D] in
theorem overlap_registers (π σ : Perm I) :
    overlap D π σ = ∑ u : Registers I D, bell π u.1 u.2 * bell σ u.1 u.2 := by
  rw [Fintype.sum_prod_type, sum_comm]
  rfl

theorem density_trace {s : Finset (Perm I)} (hs : s.Nonempty) :
    ∑ u, density D s u u = 1 := by
  have hs' : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
  unfold density
  rw [← sum_div, sum_comm]
  simp_rw [← overlap_registers, overlap_self]
  simp [hs']

private theorem exchange {A B : Type} (s : Finset A) (t : Finset B)
    (f : A → A → B → B → ℝ) :
    (∑ u ∈ s, ∑ v ∈ s, ∑ π ∈ t, ∑ σ ∈ t, f u v π σ) =
      ∑ π ∈ t, ∑ σ ∈ t, ∑ u ∈ s, ∑ v ∈ s, f u v π σ := by
  rw [← sum_product' s s, ← sum_product' t t]
  simp_rw [← sum_product' t t, ← sum_product' s s]
  rw [sum_comm]

private theorem gram {A B : Type} (s : Finset A) (t : Finset B)
    (w : B → A → ℝ) :
    (∑ u ∈ s, ∑ v ∈ s, ((∑ π ∈ t, w π u * w π v) / (t.card : ℝ)) *
      ((∑ σ ∈ t, w σ v * w σ u) / (t.card : ℝ))) =
      (∑ π ∈ t, ∑ σ ∈ t, (∑ u ∈ s, w π u * w σ u) ^ 2) / (t.card : ℝ) ^ 2 := by
  simp_rw [div_mul_div_comm, ← sum_div, sq, sum_mul_sum]
  rw [exchange]
  congr 1
  refine sum_congr rfl (fun π _ => sum_congr rfl (fun σ _ => ?_))
  refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
  ring

omit [Nonempty D] in
theorem purity_eq (s : Finset (Perm I)) :
    purity D s = (∑ π ∈ s, ∑ σ ∈ s, overlap D π σ ^ 2) / (s.card : ℝ) ^ 2 := by
  simp_rw [overlap_registers]
  exact gram (univ : Finset (Registers I D)) s (fun π u => bell π u.1 u.2)

/-- A packing of `M` pairings at distance at least `k` has purity
at most `1/M + d^(-k)`. -/
theorem purity_le {s : Finset (Perm I)} {k : ℕ} (hs : s.Nonempty)
    (hsep : ∀ π ∈ s, ∀ σ ∈ s, π ≠ σ → k ≤ distance π σ) :
    purity D s ≤ 1 / (s.card : ℝ) + 1 / (Fintype.card D : ℝ) ^ k := by
  have hm : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hd : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [purity_eq]
  refine le_trans (div_le_div_of_nonneg_right (overlap_sum_le D hsep) (sq_nonneg _)) ?_
  exact le_of_eq (by field_simp; ring)

/-- A common lower bound for the purity of every nonempty uniform
submixture gives a covering bound whenever `p` exceeds the overlap term.
No independence or probability law on the hidden pairing is required. -/
theorem cover_of_purity (s : Finset (Perm I)) (r : ℕ) {p : ℝ}
    (hp : ∀ t ⊆ s, t.Nonempty → p ≤ purity D t) :
    ∃ t : Finset (Perm I), t ⊆ s ∧
      (t.card : ℝ) * (p - 1 / (Fintype.card D : ℝ) ^ (r + 1)) ≤ 1 ∧
      ∀ π ∈ s, ∃ σ ∈ t, distance π σ ≤ r := by
  obtain ⟨t, ht, hsep, hc⟩ := separated_cover s r
  refine ⟨t, ht, ?_, hc⟩
  rcases t.eq_empty_or_nonempty with h | h
  · simp [h]
  have hm : 0 < (t.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
  rw [mul_comm, ← le_div_iff₀ hm, sub_le_iff_le_add]
  exact (hp t ht h).trans (purity_le D h hsep)

end
end Distinctions.Observer.Pairing

