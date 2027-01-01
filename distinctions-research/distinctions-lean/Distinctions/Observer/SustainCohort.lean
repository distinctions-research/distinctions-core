module

public import Distinctions.Observer.SustainReceipts
public import Distinctions.Observer.SustainTail
public import Distinctions.Observer.SustainCoverage
public import Distinctions.Observer.SustainBridge

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit
open Law

theorem ruin_nonneg {n : ℤ} (hn : 1 ≤ n) (t : ℕ) (k z cap : ℤ) :
    0 ≤ ruin n cap t k z := by
  induction t generalizing k z with
  | zero => rw [ruin]; split <;> norm_num
  | succ t ih =>
    rw [ruin]
    split
    · norm_num
    rename_i a
    split
    · exact le_rfl
    rename_i b
    rw [← Law.flat (kernel n k) 0]
    exact Law.mono (kernel_valid hn (by omega) (by omega)) (fun _ _ _ _ _ => ih _ _)

namespace MixedSites

variable {I : Type*} [DecidableEq I] [Fintype I]

theorem range_count (s : Population I) (b : Bool) {n : ℤ}
    (card : (Fintype.card I : ℤ) = 32*n) :
    0 ≤ count s b ∧ count s b ≤ 32*n ∧ count s (!b) = 32*n-count s b := by
  have t := Census.population s.1 b
  unfold count
  omega

theorem lump (s : Population I) (b : Bool) (z cap n : ℤ)
    (hn : 1 ≤ n) (card : (Fintype.card I : ℤ) = 32*n) (f : ℤ → ℤ → ℝ) :
    (∑ w : Trial I, price w * f (count (change s w) b) (min cap (z+cash s w))) =
      (kernel n (count s b)).avg (fun i j => f (count s b+i) (min cap (z+j))) := by
  simpa only [show ∀ a b : ℤ, a + (b-a) = b from fun a b => by omega] using joint s b
    (fun i j => f (count s b+i) (min cap (z+j))) n hn card

/-- The last stretch follows actual site draws. Each sale decreases the
outstanding delivery quota. A recharge increases it. -/
def short (n cap : ℤ) (b : Bool) : ℕ → Population I → ℤ → ℤ → ℝ
  | 0, s, z, q => if count s b < 28*n ∨ z < 0 ∨ 0 < q then 1 else 0
  | t+1, s, z, q => if count s b < 28*n ∨ z < 0 then 1 else
      ∑ w : Trial I, price w * short n cap b t (change s w) (min cap (z+cash s w)) (q-sold s w)

theorem quota {n : ℤ} (hn : 1 ≤ n) (card : (Fintype.card I : ℤ) = 32*n)
    (cap : ℤ) (b : Bool) (t : ℕ) (s : Population I) (z q : ℤ)
    (hq : 3*q ≤ (t:ℤ)-z+2) :
    short n cap b t s z q = ruin n cap t (count s b) z := by
  induction t generalizing s z q with
  | zero =>
    rw [short,ruin]
    split_ifs <;> first | rfl | omega
  | succ t ih =>
    have r := (range_count s b card).2.1
    rw [short,ruin,if_neg (not_lt.mpr r)]
    split
    · rfl
    · rw [← lump s b z cap n hn card (ruin n cap t)]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      apply congrArg (price w * ·)
      exact ih _ _ _ (by rw [receipt]; omega)

/-- First W service attempts keep track of the actual occupants.
Any money or sign failure takes precedence. At W we require complete
turnover and continue counting ordinary service failures for t more draws. -/
def audit (n cap : ℤ) (b : Bool) (t : ℕ) : ℕ → Population I → ℤ → ℝ
  | 0, s, z => if ∃ i, s.2 i = true then 1 else short n cap b t s z (((t:ℤ)-z+2)/3)
  | W+1, s, z => if count s b < 28*n ∨ z < 0 then 1 else
      ∑ w : Trial I, price w * audit n cap b t W (change s w) (min cap (z+cash s w))

theorem audit_le {n : ℤ} (hn : 1 ≤ n) (card : (Fintype.card I : ℤ) = 32*n)
    (hI : 32 ≤ Fintype.card I) (cap : ℤ) (b : Bool) (t W : ℕ) (s : Population I) (z : ℤ) :
    let P := process I hI
    audit n cap b t W s z ≤ ruin n cap (t+W) (count s b) z + P.after W P.survivors s := by
  intro P
  induction W generalizing s z with
  | zero =>
    rw [audit, Nat.add_zero,Recruitment.after, quota hn card cap b t s z _ (by omega)]
    refine le_trans ?_ (add_le_add le_rfl (P.missed_le_survivors s))
    change _ ≤ _ + (if ∃ i, s.2 i = true then (1:ℝ) else 0)
    split <;> linarith [ruin_nonneg hn t (count s b) z cap]
  | succ W ih =>
    have r := (range_count s b card).2.1
    rw [audit, Nat.add_succ,ruin,if_neg (not_lt.mpr r)]
    split
    · have p : 0 ≤ P.after (W+1) P.survivors s := by
        have pos (m : ℕ) (x : Population I) : 0 ≤ P.after m P.survivors x := by
          induction m generalizing x with
          | zero => exact Finset.sum_nonneg (fun i _ => P.alive_nonneg i x)
          | succ m a =>
              rw [Recruitment.after,Recruitment.expect]
              exact Finset.sum_nonneg (fun w _ => mul_nonneg (P.nonneg _ _) (a _))
        exact pos _ _
      exact le_add_of_nonneg_right p
    · rw [← lump s b z cap n hn card (ruin n cap (t+W)), Recruitment.after, Recruitment.expect,
        ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro w _
      change _ ≤ price w * _ + price w * P.after W P.survivors (change s w)
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (ih _ _) (price_nonnegative hI w)


def chooseSide (n : ℤ) (s : Population I) : Bool := decide (32*n-count s true ≤ count s true)

def first (n cap : ℤ) (t W : ℕ) (s : Population I) (z : ℤ) : ℝ :=
  audit n cap (chooseSide n s) t W (s.1,fun _ => true) z

def missed (I : Type*) [Fintype I] (W : ℕ) :=
  (Fintype.card I : ℝ) * Recruitment.retention (Fintype.card I) ^ W

theorem first_le {n : ℤ} (hn : 1 ≤ n) (card : (Fintype.card I : ℤ) = 32*n)
    (cap : ℤ) (t W : ℕ) (s : Population I) (z : ℤ) :
    first n cap t W s z ≤
      ruin n cap (t+W) (max (count s true) (32*n-count s true)) z + missed I W := by
  have hI : 32 ≤ Fintype.card I := by omega
  have eq : count (s.1,fun _ => true) (chooseSide n s) =
      max (count s true) (32*n-count s true) := by
    change count s _ = _
    have o : count s false = 32*n-count s true := (range_count s true card).2.2
    unfold chooseSide
    by_cases p : 32*n-count s true ≤ count s true
    · simp [p,max_eq_left p]
    · simp [p,o,max_eq_right (le_of_not_ge p)]
  apply (audit_le hn card hI cap (chooseSide n s) t W (s.1,fun _ => true) z).trans
  dsimp only
  rw [eq]
  exact add_le_add le_rfl ((process I hI).expected_survivors hI _ _)

/-- Requiring the entire launch cohort to depart by W. Neither resetting audit
flags nor designating a sign changes the draws or the state of any reader. -/
def loss (n cap : ℤ) (t W : ℕ) : ℕ → Population I → ℤ → ℝ
  | 0, s, z => if inside n (count s true) then 1 else first n cap t W s z
  | h+1, s, z => if inside n (count s true) then
      ∑ w : Trial I, price w * loss n cap t W h (change s w) (min cap (z+cash s w))
    else first n cap t W s z

theorem union_bound {n : ℤ} (hn : 1 ≤ n) (card : (Fintype.card I : ℤ) = 32*n)
    (cap : ℤ) (t W h : ℕ) (s : Population I) (z : ℤ) :
    loss n cap t W h s z ≤ failure n cap (t+W) h (count s true) z + missed I W := by
  have hI : 32 ≤ Fintype.card I := by omega
  induction h generalizing s z with
  | zero =>
    rw [loss,failure]
    split
    · apply le_add_of_nonneg_right
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Recruitment.retention_nonnegative hI) _)
    · exact first_le hn card _ _ _ _ _
  | succ h ih =>
    rw [loss,failure]
    split
    · rw [← lump s true z cap n hn card (failure n cap (t+W) h)]
      calc
        _ ≤ ∑ w : Trial I, price w *
            (failure n cap (t+W) h (count (change s w) true) (min cap (z+cash s w)) + missed I W) :=
          Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (ih _ _) (price_nonnegative hI w))
        _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, price_total hI,one_mul]
    · exact first_le hn card _ _ _ _ _


/-- One population must start, serve, afford every debit and replace
all occupants present at launch, on the same draws. -/
theorem sustain {n : ℤ} (hn : 1 ≤ n) (card : (Fintype.card I : ℤ) = 32*n)
    (R : ℤ) (h W t : ℕ) (s : Population I) :
    let C : ℤ := R + 4*h
    loss n C t W h s C ≤ (1 + size n/12)*discount (size n)^h +
      (((t+W:ℕ):ℝ)+1)*leak n R + missed I W := by
  intro C
  have r := range_count s true card
  exact (union_bound hn card C t W h s C).trans
    (add_le_add (population hn r.1 r.2.1 h (t+W) (R := R)) le_rfl)

end MixedSites
end Distinctions.Observer.Recruit
