module

public import Distinctions.Observer.ReturnTransfer
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Equality in the weighted path bound

Use two strings of bits. Each scan predicts its own string and flips
the other. The two launch laws reweight opposite strings by the square
of an eigenvector. At every cut detailed balance then makes the two
weighted path scores identical, including on forbidden pairs.
-/

noncomputable section
namespace Distinctions.Observer.ReturnPath.Tight
open Finset

def level (z : ℝ) (m : Bool) := if m then root z - 1 else 1

theorem balance (z : ℝ) (m n : Bool) :
    level z m ^ 2 * entry z m n = level z n ^ 2 * entry z n m := by
  have eq : (root z - 1)^2 * (root z - z) = root z - 1 := by
    rw [sq,mul_assoc,cross,mul_one]
  cases m <;> cases n <;> simp [level,entry,eq]

abbrev Pair (I : Type*) := (I → Bool) × (I → Bool)
variable {I : Type*}

def M (i : I) (x : Pair I) := x.1 i
def N (i : I) (x : Pair I) := x.2 i
def D (i : I) (x : Pair I) := M i x ^^ N i x

theorem agree (i : I) (x : Pair I) : N i x = (M i x ^^ D i x) := by
  simp [D]

variable [Fintype I]

def weight (z : ℝ) (f : I → Bool) := ∏ i, level z (f i) ^ 2

theorem positive {z : ℝ} (hl : 0 ≤ z) (hh : z ≤ 1) (f : I → Bool) :
    0 < weight z f := by
  have h := (root_bounds hl hh).1
  apply prod_pos
  intro i _
  have a : 0 < level z (f i) := by unfold level; split <;> linarith
  positivity

def normalizer (I : Type*) [Fintype I] (z : ℝ) [DecidableEq I] :=
  ∑ x : Pair I, weight z x.1

variable [LinearOrder I]

def μ (z : ℝ) (x : Pair I) := weight z x.1 / normalizer I z
def ν (z : ℝ) (x : Pair I) := weight z x.2 / normalizer I z

theorem norm_pos {z : ℝ} (hl : 0 ≤ z) (hh : z ≤ 1) : 0 < normalizer I z :=
  sum_pos (fun x _ => positive hl hh x.1) univ_nonempty

theorem masses {z : ℝ} (hl : 0 ≤ z) (hh : z ≤ 1) :
    (∑ x : Pair I, μ z x) = 1 ∧ (∑ x : Pair I, ν z x) = 1 := by
  have left : (∑ x : Pair I, μ z x) = 1 := by
    unfold μ
    rw [← sum_div]
    exact div_self (norm_pos hl hh).ne'
  refine ⟨left,?_⟩
  exact ((Equiv.prodComm _ _).sum_comp (μ (I := I) z)).trans left

def toggle (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun f j := if j = i then !(f j) else f j
  invFun f j := if j = i then !(f j) else f j
  left_inv f := by funext j; by_cases h : j = i <;> simp [h]
  right_inv f := by funext j; by_cases h : j = i <;> simp [h]

def left (I : Type*) [Fintype I] [LinearOrder I] (z : ℝ) : Scan (μ (I := I) z) D M where
  flip i := Equiv.prodCongr (Equiv.refl _) (toggle i)
  mass _ _ := rfl
  old i j h x := by simp [D,M,N,toggle,ne_of_lt h]
  fresh i x := by simp [D,M,N,toggle]
  predicts _ _ _ _ := rfl

def right (I : Type*) [Fintype I] [LinearOrder I] (z : ℝ) :
    Scan (I := Iᵒᵈ) (ν (I := I) z) D N where
  flip i := Equiv.prodCongr (toggle (I := I) i) (Equiv.refl _)
  mass _ _ := rfl
  old i j h x := by
    have ne : (j : I) ≠ (i : I) := ne_of_lt h
    simp [D,M,N,toggle,ne]
  fresh i x := by simp [D,M,N,toggle]
  predicts _ _ _ _ := rfl

def score (z : ℝ) (x : Pair I) := μ z x * ∏ i, bet z D M i x

/-- Equality holds separately on each history. No averaging over
different histories is needed to make the two scans balance. -/
theorem same_score (z : ℝ) (x : Pair I) :
    score z x = ν z x * ∏ i, bet z D N i x := by
  unfold score μ ν weight
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← prod_mul_distrib,← prod_mul_distrib]
  apply congrArg (fun a => a / normalizer I z)
  apply prod_congr rfl
  intro i _
  have h := agree i x
  have k : (N i x ^^ D i x) = M i x := by rw [h]; simp
  unfold bet
  rw [← h,k]
  exact balance z _ _

theorem amount (z : ℝ) (x : Pair I) :
    score z x ^ 2 = μ z x * ν z x * (∏ i, penalty z (M i x) (N i x)) ^ 2 := by
  have eq : (∏ i, penalty z (M i x) (N i x)) ^ 2 =
      (∏ i, bet z D M i x) * ∏ i, bet z D N i x := by
    rw [← prod_mul_distrib,← prod_pow]
    exact prod_congr rfl fun i _ => (dual_bets z i x (agree i x)).symm
  rw [eq,sq]
  conv_lhs => rhs; rw [same_score]
  unfold score
  ring

theorem total {z : ℝ} (hl : 0 ≤ z) (hh : z ≤ 1) :
    ∑ x : Pair I, score z x = (root z / 2) ^ Fintype.card I := by
  unfold score
  rw [paired_sum ((left I z).pairs z),card_univ,(masses hl hh).1,mul_one]

/-- For every finite ordered set of cuts and every allowed penalty,
the constant in the path inequality is attained by probability laws.
Both laws have full support even at penalty zero. -/
theorem sharp (I : Type*) [Fintype I] [LinearOrder I] {z : ℝ} (hl : 0 ≤ z) (hh : z ≤ 1) :
    ∃ p q s : Pair I → ℝ,
      Nonempty (Scan p D M) ∧ Nonempty (Scan (I := Iᵒᵈ) q D N) ∧
      (∀ x, 0 < p x) ∧ (∀ x, 0 < q x) ∧
      (∑ x, p x) = 1 ∧ (∑ x, q x) = 1 ∧
      (∀ x, 0 ≤ s x) ∧
      (∀ x : Pair I, ∀ i, N i x = (M i x ^^ D i x)) ∧
      (∀ x, s x ^ 2 = p x * q x * (∏ i, penalty z (M i x) (N i x)) ^ 2) ∧
      ∑ x, s x = (root z / 2) ^ Fintype.card I * ((∑ x, p x) + ∑ x, q x) / 2 := by
  have mp : ∀ x : Pair I, 0 < μ z x :=
    fun x => div_pos (positive hl hh x.1) (norm_pos hl hh)
  have np : ∀ x : Pair I, 0 < ν z x :=
    fun x => div_pos (positive hl hh x.2) (norm_pos hl hh)
  obtain ⟨p,q⟩ := masses (I := I) hl hh
  refine ⟨μ z,ν z,score z,⟨left I z⟩,⟨right I z⟩,mp,np,p,q,?_,fun x i => agree i x,amount z,?_⟩
  · exact fun x => mul_nonneg (mp x).le (prod_nonneg fun i _ => entry_nonneg hl hh _ _)
  rw [p,q,total hl hh]
  ring

end Distinctions.Observer.ReturnPath.Tight
