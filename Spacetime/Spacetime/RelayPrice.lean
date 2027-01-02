module
public import Spacetime.RelayTrigger
public import Spacetime.Triangles

/-!
# Many §33. Matching a lower bound for symmetric relays

Compare the two rectangular blocks of a symmetric transition matrix.
The lower bound only uses those blocks. The witness chooses uniformly
among involutions of the entire state space, including the blank pair.
-/
@[expose] public section
noncomputable section
namespace RelayPrice
open Finset RelayTrigger
variable {A : Type} [Fintype A]

/-- Rows of F are indexed by the two kinds of mixed input, columns by
active pairs. G is the reverse block. No uniformity of entries is needed. -/
theorem lower [Nonempty A] (F : (Bool × A) → (A × A) → ℝ)
    (G : (A × A) → (Bool × A) → ℝ)
    (symm : ∀ i j, F i j = G j i) (transmit : ∀ i, ∑ j, F i j = 1) :
    ∃ j, 2 / (Fintype.card A : ℝ) ≤ ∑ i, G j i := by
  have q : (Fintype.card A : ℝ) ≠ 0 := by positivity
  have h : (∑ _j : A × A, 2 / (Fintype.card A : ℝ)) ≤ ∑ j, ∑ i, G j i := by
    simp_rw [← symm]
    rw [← sum_comm (f := F)]
    simp [transmit, Fintype.card_prod]
    field_simp
    linarith
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨j,hj⟩

def cyclic (n : ℕ) : Table (Fin (n+2)) (Fin (n+2)) where
  shift h a := h + a
  undo h b := b - h
  sel a b := b - a
  succ h := h + 1
  pred h := h - 1
  ul := by intros; simp
  ur := by intros; simp
  pick := by intros; rw [eq_sub_iff_add_eq]
  sl := by intros; simp
  sr := by intros; simp
  ne := by intro h; simp

variable [DecidableEq A]
abbrev State (A : Type) := Option A × Option A

def kernel (t : Table A A) (x y : State A) : ℝ :=
  (∑ h, if t.step h x = y then (1 : ℝ) else 0) / Fintype.card A

theorem symmetric (t : Table A A) (x y : State A) : kernel t x y = kernel t y x := by
  have eq (h : A) : t.step h x = y ↔ t.step h y = x := by
    constructor <;> intro e <;> rw [← e, t.reverse]
  unfold kernel
  simp_rw [eq]

theorem nonnegative (t : Table A A) (x y : State A) : 0 ≤ kernel t x y := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun _ _ => by split <;> norm_num

theorem stochastic [Nonempty A] (t : Table A A) (x : State A) :
    ∑ y, kernel t x y = 1 := by
  unfold kernel
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  have q : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [q]

open scoped Classical in
theorem loss (t : Table A A) (a b : A) :
    (∑ y with ¬Table.lit y, kernel t (some a,some b) y) = 2 / (Fintype.card A : ℝ) := by
  classical
  obtain ⟨i,j,ne,h⟩ := t.exactlyTwo a b
  unfold kernel
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_filter, mem_univ, true_and, h]
  rw [sum_boole]
  have e : (univ.filter fun x => x = i ∨ x = j) = {i,j} := by ext; simp
  rw [e, card_pair ne]
  norm_num

open scoped Classical in
theorem certain [Nonempty A] (t : Table A A) (a : A) :
    (∑ y with Table.lit y, kernel t (some a,none) y) = 1 ∧
    (∑ y with Table.lit y, kernel t (none,some a) y) = 1 := by
  have aux (x : State A) (h : ∀ i, Table.lit (t.step i x)) :
      (∑ y with Table.lit y, kernel t x y) = 1 := by
    rw [← stochastic t x]
    apply sum_subset (filter_subset _ _)
    intro y hy hn
    have ne (i : A) : t.step i x ≠ y := by
      intro e
      exact hn (mem_filter.mpr ⟨hy, e ▸ h i⟩)
    simp [kernel, ne]
  exact ⟨aux _ (fun i => (t.transmit i a).1), aux _ (fun i => (t.transmit i a).2)⟩

end RelayPrice
