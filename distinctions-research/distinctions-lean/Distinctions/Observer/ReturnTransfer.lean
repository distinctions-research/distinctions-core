module

public import Distinctions.Observer.ReturnPath

@[expose] public section

/-!
# The two by two transfer rule

The two rows add to the same number. Exchanging the indices leaves the
diagonal fixed and multiplies the two off-diagonal entries to one.
These two equations replace a spectral decomposition and also work when
the forbidden entry is exactly zero.
-/

noncomputable section
namespace Distinctions.Observer.ReturnPath
open Finset

def root (z : ℝ) := (1 + z + Real.sqrt ((1 - z)^2 + 4)) / 2

theorem cross (z : ℝ) : (root z - 1) * (root z - z) = 1 := by
  unfold root
  nlinarith [Real.sq_sqrt (show 0 ≤ (1-z)^2+4 by positivity)]

theorem root_bounds {z : ℝ} (hl : 0 ≤ z) (hh : z ≤ 1) :
    1 < root z ∧ root z ≤ 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ (1-z)^2+4 by positivity)
  have hp := Real.sqrt_nonneg ((1-z)^2+4)
  unfold root
  constructor <;> nlinarith [sq_nonneg (1-z)]

def entry (z : ℝ) : Bool → Bool → ℝ
  | false, false => 1
  | false, true  => root z - 1
  | true, false  => root z - z
  | true, true   => z

def penalty (z : ℝ) (m n : Bool) := if m && n then z else (1 : ℝ)

theorem reciprocal (z : ℝ) (m n : Bool) :
    entry z m n * entry z n m = penalty z m n ^ 2 := by
  cases m <;> cases n <;> simp [entry, penalty, sq, cross, mul_comm (root z - z)]

theorem entry_nonneg {z : ℝ} (hl : 0 ≤ z) (hh : z ≤ 1) (m n : Bool) :
    0 ≤ entry z m n := by
  obtain ⟨h,_⟩ := root_bounds hl hh
  cases m <;> cases n <;> simp only [entry] <;> linarith

variable {I Ω : Type*}

/-- A fresh challenge can be toggled without changing any previous
challenge, or any prediction up through the current cut. -/
structure Scan [LinearOrder I] (μ : Ω → ℝ) (D M : I → Ω → Bool) where
  flip : I → Ω ≃ Ω
  mass : ∀ i x, μ (flip i x) = μ x
  old : ∀ i j, j < i → ∀ x, D j (flip i x) = D j x
  fresh : ∀ i x, D i (flip i x) = !(D i x)
  predicts : ∀ i j, j ≤ i → ∀ x, M j (flip i x) = M j x

def bet (z : ℝ) (D M : I → Ω → Bool) (i : I) (x : Ω) :=
  entry z (M i x) (M i x ^^ D i x)

variable [LinearOrder I] {μ ν : Ω → ℝ} {D M N : I → Ω → Bool}

def Scan.pairs (p : Scan μ D M) (z : ℝ) : Paired μ (bet z D M) (root z / 2) where
  flip := p.flip
  same := p.mass
  past i j h x := by unfold bet; rw [p.predicts i j h.le, p.old i j h]
  total i x := by
    unfold bet
    rw [p.predicts i i le_rfl, p.fresh]
    cases M i x <;> cases D i x <;> simp [entry] <;> ring

omit [LinearOrder I] in
theorem dual_bets (z : ℝ) (i : I) (x : Ω) (h : N i x = (M i x ^^ D i x)) :
    bet z D M i x * bet z D N i x = penalty z (M i x) (N i x) ^ 2 := by
  unfold bet
  rw [← h, show (N i x ^^ D i x) = M i x by rw [h]; simp]
  exact reciprocal _ _ _

variable [Fintype I] [Fintype Ω]

/-- Weighted path inequality. A path with nonzero score must have a
common report at each cut. Only these paths incur the mismatch penalty. -/
theorem transfer {z : ℝ} (hl : 0 ≤ z) (hh : z ≤ 1)
    (left : Scan μ D M) (right : Scan (I := Iᵒᵈ) ν D N)
    (hm : ∀ x, 0 ≤ μ x) (hn : ∀ x, 0 ≤ ν x)
    (score : Ω → ℝ)
    (agrees : ∀ x, score x ≠ 0 → ∀ i, N i x = (M i x ^^ D i x))
    (amount : ∀ x, score x ≠ 0 → score x ^ 2 =
      μ x * ν x * (∏ i, penalty z (M i x) (N i x)) ^ 2) :
    ∑ x, score x ≤ (root z / 2) ^ Fintype.card I * ((∑ x, μ x) + ∑ x, ν x) / 2 := by
  apply overlap (left.pairs z) (right.pairs z)
    (fun _ _ => entry_nonneg hl hh _ _) (fun _ _ => entry_nonneg hl hh _ _) hm hn
  intro x hx
  rw [amount x hx, ← prod_pow]
  exact congrArg _ (prod_congr rfl fun i _ => (dual_bets z i x (agrees x hx i)).symm)

/-- At unit mass per word this bounds the actual cardinality of *any*
set of successful histories, including a subset chosen by other stations. -/
theorem forbidden_pair (left : Scan (fun _ => 1) D M)
    (right : Scan (I := Iᵒᵈ) (fun _ => 1) D N) (S : Finset Ω)
    (same : ∀ x ∈ S, ∀ i, N i x = (M i x ^^ D i x))
    (good : ∀ x ∈ S, ∀ i, ¬(M i x = true ∧ N i x = true)) :
    (S.card : ℝ) ≤ (root 0 / 2) ^ Fintype.card I * Fintype.card Ω := by
  classical
  let score := fun x => if x ∈ S then (1 : ℝ) else 0
  have mem (x) (h : score x ≠ 0) : x ∈ S := by simpa [score] using h
  have h := transfer (z := 0) le_rfl zero_le_one left right (fun _ => zero_le_one)
    (fun _ => zero_le_one) score (fun x hx => same x (mem x hx)) (by
      intro x hx
      have hs := mem x hx
      have h1 (i) : penalty 0 (M i x) (N i x) = 1 := by simp [penalty, good x hs i]
      simp [score, hs, h1])
  simp only [score, sum_boole, filter_mem_eq_inter, univ_inter,
    sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  linarith

end Distinctions.Observer.ReturnPath
