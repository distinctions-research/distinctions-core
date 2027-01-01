module

public import Distinctions.Observer.SustainSlotSharp

@[expose] public section

/-!
# A local readout and the minimum pulse count

With one pair type idle in rank coordinates, the fair mean of the
other pair has constant overlap one half with either incoming mark.
For a common pulse, completion at the smallest counts compatible
with actual division forces a square root of exchange.
-/

namespace Distinctions.Observer.SustainSlot

variable {n : ℕ} {K A : Type*} [Field K] [Ring A]

namespace Line

variable [Algebra K A] [Algebra ℝ A] (L : Line n K A) (τ : A →ₗ[ℝ] ℝ)

omit [Algebra K A] in
theorem marks_distinct (ortho : L.Orthonormal τ) : Function.Injective L.mark := by
  intro u v h
  by_contra ne
  have t := ortho u v
  rw [if_neg ne, h, ortho, if_pos rfl] at t
  exact one_ne_zero t

/-- The reader samples a side of a specified gap with equal probability. -/
noncomputable def reader (k : Cut n) (b : Bool) : A := (2 : ℝ)⁻¹ • L.pairSum k b

theorem reader_fixed (b : Bool) (idle : ∀ u, L.phase u (!b) = 1) (k : Cut n) :
    L.Fixed (L.reader k b) := by
  intro u
  change L.reader k b * L.passage u = L.passage u * L.reader k b
  rw [reader, smul_mul_assoc, mul_smul_comm, (L.fixed_pair b idle k u).eq]

omit [Algebra K A] in
theorem reader_value (ortho : L.Orthonormal τ) (k : Cut n) (b : Bool) :
    τ (L.mark (k.left,b) * L.reader k b) = 1/2 ∧
    τ (L.mark (k.right,!b) * L.reader k b) = 1/2 ∧
    τ (L.reader k b * L.reader k b) = 1/2 := by
  have ne : ((k.left,b) : Slot n) ≠ (k.right,!b) := by
    intro e
    have eq : k.left = k.right := congrArg Prod.fst e
    have := k.adjacent
    omega
  have a : τ (L.mark (k.left,b) * L.reader k b) = 1/2 := by
    rw [reader, pairSum, mul_smul_comm, mul_add, map_smul, map_add, ortho, ortho,
      if_pos rfl, if_neg ne, smul_eq_mul]
    norm_num
  have c : τ (L.mark (k.right,!b) * L.reader k b) = 1/2 := by
    rw [reader, pairSum, mul_smul_comm, mul_add, map_smul, map_add, ortho, ortho,
      if_neg ne.symm, if_pos rfl, smul_eq_mul]
    norm_num
  refine ⟨a,c,?_⟩
  change τ (((2:ℝ)⁻¹ • (L.mark (k.left,b) + L.mark (k.right,!b))) * L.reader k b) = 1/2
  rw [smul_mul_assoc, add_mul, map_smul, map_add, a, c, smul_eq_mul]
  norm_num

end Line

/-- Relative phase z before the rank interchange. Exchange is phase −1.
A divided use excludes both extreme phases. -/
def DividesSignal (z : K) : Prop := z ≠ 1 ∧ z ≠ -1

theorem minimum_counts (z : K) (j l : ℕ) (hj : 0 < j) (hl : 0 < l)
    (done : z ^ j = -1 ∨ z ^ l = -1)
    (split : DividesSignal (z ^ j) ∨ DividesSignal (z ^ l))
    (cost : j + l ≤ 3) :
    ((j = 1 ∧ l = 2) ∨ (j = 2 ∧ l = 1)) ∧ z ^ 2 = -1 := by
  have distinct : j ≠ l := by
    rintro rfl
    rcases done with d | d <;> rcases split with s | s <;> exact s.2 d
  have not_swap : z ≠ -1 := by
    rintro rfl
    have cases : (j = 1 ∧ l = 2) ∨ (j = 2 ∧ l = 1) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [DividesSignal] at split
  have counts : (j = 1 ∧ l = 2) ∨ (j = 2 ∧ l = 1) := by omega
  refine ⟨counts, ?_⟩
  rcases counts with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa [not_swap] using done

/-- Every square root realizes the phase requirements at counts one and two. -/
theorem attain_counts [CharZero K] {z : K} (square : z ^ 2 = -1) :
    DividesSignal (z ^ 1) ∧ z ^ 2 = -1 := by
  have ne : (1 : K) ≠ -1 := by norm_num
  rw [pow_one]
  refine ⟨⟨?_,?_⟩, square⟩
  · rintro rfl
    rw [one_pow] at square
    exact ne square
  · rintro rfl
    rw [neg_sq, one_pow] at square
    exact ne square

/-- The two relative phases are opposite choices of imaginary unit. -/
theorem root_choices {z i : K} (square : z ^ 2 = -1) (imag : i ^ 2 = -1) :
    z = i ∨ z = -i :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (square.trans imag.symm)

end Distinctions.Observer.SustainSlot
