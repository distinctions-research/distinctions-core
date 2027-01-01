module

public import Distinctions.Observer.ReturnTransfer
public import Distinctions.Observer.ReturnGap

@[expose] public section

/-!
# A prediction code for the one-pass information cost

Each row is the likelihood ratio of the hidden challenge given the
observed mismatch, relative to a fair coin. The code puts zero weight
on impossible events. A row never observed is assigned the fair code.
The comparison therefore needs no lower bound on the error rate.
-/

noncomputable section
namespace Distinctions.Observer.ReturnArrow
open Real Finset ReturnPath

/-- Entries indexed by challenge and mistake. -/
def cell (u e : ℝ) : Bool → Bool → ℝ
  | false, false => 1/2 - e
  | false, true  => e
  | true, false  => 1/2 - u
  | true, true   => u

def row (u e : ℝ) (m : Bool) := cell u e false m + cell u e true m

def code (u e : ℝ) (d m : Bool) :=
  if row u e m = 0 then 1 else 2 * cell u e d m / row u e m

theorem fair_code (u e : ℝ) (d m : Bool) : code u e d m + code u e (!d) m = 2 := by
  by_cases h : row u e m = 0
  · norm_num [code,h]
  simp only [code, if_neg h, ← add_div, ← mul_add]
  have eq : cell u e d m + cell u e (!d) m = row u e m := by
    cases d <;> simp [row,add_comm]
  rw [eq, mul_div_cancel_right₀ _ h]

variable {u e : ℝ}

theorem cell_nonneg (hu : u ∈ Set.Icc (0:ℝ) (1/2)) (he : e ∈ Set.Icc (0:ℝ) (1/2))
    (d m : Bool) : 0 ≤ cell u e d m := by
  cases d <;> cases m <;> simp only [cell] <;> linarith [hu.1,hu.2,he.1,he.2]

theorem code_pos (hu : u ∈ Set.Icc (0:ℝ) (1/2)) (he : e ∈ Set.Icc (0:ℝ) (1/2))
    {d m : Bool} (hp : 0 < cell u e d m) : 0 < code u e d m := by
  have h : 0 < row u e m := by
    cases d
    · exact add_pos_of_pos_of_nonneg hp (cell_nonneg hu he _ _)
    · exact add_pos_of_nonneg_of_pos (cell_nonneg hu he _ _) hp
  rw [code, if_neg h.ne']
  exact div_pos (by positivity) h

theorem weighted_log (hu : u ∈ Set.Icc (0:ℝ) (1/2)) (he : e ∈ Set.Icc (0:ℝ) (1/2)) (d m : Bool) :
    cell u e d m * log (code u e d m) =
    cell u e d m * (log (2 * cell u e d m) - log (row u e m)) := by
  by_cases h : cell u e d m = 0
  · simp [h]
  by_cases b : row u e m = 0
  · exfalso
    apply h
    unfold row at b
    cases d <;> linarith [cell_nonneg hu he false m,cell_nonneg hu he true m]
  rw [code, if_neg b, log_div (mul_ne_zero (by norm_num) h) b]

def table (u e : ℝ) (g : Bool → Bool → ℝ) :=
  ∑ d, ∑ m, cell u e d m * g d m

theorem price_identity (hu : u ∈ Set.Icc (0:ℝ) (1/2)) (he : e ∈ Set.Icc (0:ℝ) (1/2)) :
    table u e (fun d m => log (code u e d m)) = price u e * log 2 := by
  unfold table price
  rw [div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']
  simp only [Fintype.sum_bool, weighted_log hu he]
  simp only [row, cell, binEntropy, log_inv]
  rw [show (1/2:ℝ)-e+(1/2-u) = 1-(u+e) by ring,
    show 2*(1/2-e) = 1-2*e by ring, show 2*(1/2-u) = 1-2*u by ring,
    add_comm e u]
  ring

variable {I Ω : Type*} [LinearOrder I] {q : Ω → ℝ} {D M : I → Ω → Bool}

def paired_code (s : Scan q D M) (u e : ℝ) :
    Paired q (fun i x => code u e (D i x) (M i x)) 1 where
  flip := s.flip
  same := s.mass
  past i j h x := by rw [s.old i j h, s.predicts i j h.le]
  total i x := by rw [s.fresh, s.predicts i i le_rfl, fair_code, mul_one]

end Distinctions.Observer.ReturnArrow
