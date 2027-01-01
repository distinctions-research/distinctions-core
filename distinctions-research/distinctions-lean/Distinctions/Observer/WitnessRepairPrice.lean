module

public import Distinctions.Observer.WitnessRepairWindow
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# A finite prefix price for private repair

A sample can represent a finite window from an arbitrary stationary process.
Only equal weighted counts of the displayed signatures are needed. Correlation
across successive visits is unrestricted. The permanently clean sector has
already been removed, so a quiet state is an available quiet state.
-/

namespace Distinctions.Observer.WitnessRepair.Window
open Finset

variable {Ω : Type} [Fintype Ω]

structure Sample (Ω : Type) where
  path : Ω → Track
  mass : Ω → ℝ
  positive : ∀ x, 0 ≤ mass x

variable (s : Sample Ω)

def count (g : Track → ℕ) := ∑ x, s.mass x * (g (s.path x) : ℝ)

theorem count_add (g h : Track → ℕ) :
    count s (fun f => g f + h f) = count s g + count s h := by
  simp only [count, Nat.cast_add, mul_add, sum_add_distrib]

theorem count_scale (r : ℕ) (g : Track → ℕ) :
    count s (fun f => r * g f) = r * count s g := by
  unfold count
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by rw [Nat.cast_mul, mul_left_comm]

theorem count_mono {g h : Track → ℕ} (le : ∀ f, g f ≤ h f) : count s g ≤ count s h :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le _)) (s.positive x)

theorem count_sum (n : ℕ) (g : ℕ → Track → ℕ) :
    count s (fun f => ∑ j ∈ range n, g j f) = ∑ j ∈ range n, count s (g j) := by
  simp only [count, Nat.cast_sum, mul_sum]
  rw [sum_comm]

/-- A mark, a count and an endpoint suffice for all prices. -/
def Steady (n : ℕ) : Prop :=
  ∀ i k, i+k ≤ n → ∀ g : ℕ → ℕ → ℕ → ℕ,
    count s (fun f => g (f.mark i) (loss f i k) (good f (i+k))) =
    count s (fun f => g (f.mark 0) (loss f 0 k) (good f k))

def starts := count s (fun f => f.mark 0)
def space := count s (fun f => good f 0)
def cost (n : ℕ) := count s (fun f => f.mark 0 * burden f n)

theorem transfer {n : ℕ} (steady : Steady s n) (q : ℕ) :
    count s (fun f => paid f q n) = count s (fun f => claims f q n n) := by
  unfold paid claims
  rw [count_sum s n (fun j f => charge f q 0 (j+1)),
    count_sum s n (fun j f => charge f q (n-1-j) (j+1))]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  simpa [charge] using (steady (n-1-i) (i+1) (by omega)
    (fun a b c => a*c*(2*q-b))).symm

/-- At finite depth n, any integer price q gives a valid bound. -/
theorem price {n : ℕ} (steady : Steady s n) (q : ℕ) :
    2*q*(n:ℝ)*starts s ≤ cost s n + (q+1)*(q:ℝ)*space s +
    q*((2*q-1:ℕ):ℝ)*starts s := by
  have a := count_mono s (fun f => forward f q n)
  have b := count_mono s (fun f => backward f q n)
  have c : count s (fun f => good f n) = space s := by
    simpa [space] using steady n 0 le_rfl (fun _ _ x => x)
  rw [count_scale, c] at b
  rw [count_scale, count_add, count_add, count_scale s (q*(2*q-1)),
    transfer s steady] at a
  have h := a.trans (add_le_add_right (add_le_add_left b _) _)
  simpa only [starts, cost, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h

/-- At k quiet slots per launch the lower envelope at any multiple
of k+2 is exact. The matching repeated pattern is given separately. -/
theorem horizon (q k : ℕ) (steady : Steady s (q*(k+2))) (slots : space s = k * starts s) :
    (q:ℝ)*((q:ℝ)*(k+2) + 1 - k)*starts s ≤ cost s (q*(k+2)) := by
  by_cases h : q = 0
  · subst q
    simp [cost, count, burden]
  have c := price s steady q
  rw [slots, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2*q),
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at c
  linarith only [c]

/-- Three dirty starts, one clean start and H labels, of which H−1
are available to hold quiet states. No assumption on H modulo three. -/
theorem packet (d H : ℕ) (steady : Steady s (d*(H+5))) (a : starts s = 3)
    (g : space s = (H:ℝ)-1) :
    9*(d:ℝ)^2*(H+5) ≤ cost s (d*(H+5)) + 3*d*(H-4:ℝ) := by
  by_cases h : d = 0
  · subst d
    simp [cost, count, burden]
  have c := price s steady (3*d)
  rw [g,a, Nat.cast_sub (by omega : 1 ≤ 2*(3*d))] at c
  push_cast at c
  linarith only [c]

end Distinctions.Observer.WitnessRepair.Window
