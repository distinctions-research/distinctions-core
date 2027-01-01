module

public import Distinctions.Observer.MotionRankGate
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Which spatial ranks ever have to trade?

Ranks index the diagonals of the full crossing plane. The meetings
of lower rank k are (i, k-i) over all integers i. Fixing just one
rare upper mark already gives a separation test for the exceptional
ranks. The stronger periodic classification uses the whole stream.
-/

noncomputable section
namespace Distinctions.Observer.MotionRank

open Function

variable {x y : Stream} {r : Bool} {k l p : ℤ}

/-- Every meeting on this diagonal has opposite colors. -/
def Exempt (x y : Stream) (k : ℤ) : Prop := ∀ i, x (k-i) ≠ y i

theorem never {trade : ℤ → ℤ → Prop}
    (h : Service x y trade) (hx : Stock x r) (hy : Stock y (!r)) :
    Exempt x y k ↔ ∀ i, ¬ trade (k-i) i := by
  simp only [Exempt,forced h hx hy,ne_eq]

theorem offset (hk : Exempt x y k) : Exempt x y l ↔ Periodic x (l-k) := by
  constructor
  · intro hl i
    have h₁ : l - (k-i) = i+(l-k) := by omega
    have h₂ : k - (k-i) = i := by omega
    have hl' := hl (k-i)
    have hk' := hk (k-i)
    rw [h₁] at hl'
    rw [h₂] at hk'
    revert hl' hk'
    cases x (i+(l-k)) <;> cases x i <;> cases y (k-i) <;> decide
  · intro h i
    rw [show l-i = k-i+(l-k) by omega,h]
    exact hk i

theorem aperiodic (h : ∀ d : ℤ, Periodic x d → d = 0)
    (hk : Exempt x y k) (hl : Exempt x y l) : l = k :=
  sub_eq_zero.mp (h _ ((offset hk).mp hl))

structure Least (x : Stream) (p : ℤ) : Prop where
  pos : 0 < p
  period : Periodic x p
  minimal : ∀ q, 0 < q → Periodic x q → p ≤ q

theorem Least.dvd (h : Least x p) (l : ℤ) : Periodic x l ↔ p ∣ l := by
  constructor
  · intro hl
    have hr : Periodic x (l%p) := by
      rw [Int.emod_def,mul_comm p]
      exact hl.sub_period (h.period.zsmul _)
    have hz := Int.emod_nonneg l (ne_of_gt h.pos)
    have hu := Int.emod_lt_of_pos l h.pos
    apply Int.dvd_of_emod_eq_zero
    by_contra hn
    exact (not_le_of_gt hu) (h.minimal _ (by omega) hr)
  · rintro ⟨z,rfl⟩
    rw [mul_comm]
    exact h.period.zsmul z

/-- If the set is nonempty, every choice of basepoint gives the
same complete residue class. -/
theorem periodic (h : Least x p) (hk : Exempt x y k) :
    Exempt x y l ↔ k ≡ l [ZMOD p] := by
  rw [offset hk,h.dvd,Int.modEq_iff_dvd]

theorem separated (hx : Stock x r) (h : Periodic x p) (hp : 0 < p) : 3 ≤ p := by
  obtain ⟨i,_,_,hi⟩ := hx.frequent 0
  have hj : x (i+p) = r := (h i).trans hi
  by_contra hh
  have he := hx.unique hi hj (by omega) (by omega)
  omega

open scoped Classical

def cost (x y : Stream) (k : ℤ) : ℕ := if Exempt x y k then 0 else 1

/-- Number of distinct required ranks in an interval of length n.
Each required rank is counted once, regardless of its visit count. -/
def count (x y : Stream) (k : ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => cost x y k + count x y (k+1) n

theorem count_eq (x y : Stream) (k : ℤ) (n : ℕ) :
    count x y k n =
      ((Finset.range n).filter fun i : ℕ => ¬ Exempt x y (k+i)).card := by
  induction n generalizing k with
  | zero => simp [count]
  | succ n ih =>
    rw [count,ih,Finset.range_add_one']
    rw [Finset.filter_insert]
    by_cases h : Exempt x y k <;>
      simp [Finset.filter_map,Function.comp_def,add_comm,add_left_comm,add_assoc,cost,h,Finset.mem_map]

theorem three (hx : Stock x r) (y : Stream) (k : ℤ) :
    2 ≤ cost x y k + cost x y (k+1) + cost x y (k+2) := by
  have gap {i j : ℤ} (a : Exempt x y i) (b : Exempt x y j)
      (h : i < j) : 3 ≤ j-i := separated hx ((offset a).mp b) (by omega)
  by_cases h₀ : Exempt x y k <;> by_cases h₁ : Exempt x y (k+1) <;>
    by_cases h₂ : Exempt x y (k+2) <;> simp only [cost,h₀,h₁,h₂,↓reduceIte]
  all_goals first
    | decide
    | have := gap h₀ h₁ (by omega); omega
    | have := gap h₀ h₂ (by omega); omega
    | have := gap h₁ h₂ (by omega); omega

/-- Every interval, including one crossing zero, contains at least
floor(2n/3) required ranks. No time-to-first-visit bound is implied. -/
theorem two_thirds (hx : Stock x r) (y : Stream) (k : ℤ) (n : ℕ) :
    2*n/3 ≤ count x y k n := by
  match n with
  | 0 | 1 => simp [count]
  | 2 =>
    have hh := three hx y k
    have hl : cost x y (k+2) ≤ 1 := by unfold cost; split <;> decide
    simp only [count]
    omega
  | n+3 =>
    simp only [count]
    have hh := three hx y k
    have ih := two_thirds hx y (k+1+1+1) n
    rw [show k+1+1 = k+2 by omega] at *
    omega
termination_by n

end Distinctions.Observer.MotionRank
