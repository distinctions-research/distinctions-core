module

public import Distinctions.Core.FiniteProbInfo

@[expose] public section

/-!
# Two-way coupling (Autonomy pp. 13, 19)

The finite calculation starts with the two no-mark probabilities conditional
on a pair of live intervals. At the reserve interface we assume the arrival
counts and conditional gain bounds. No independence between duration and
output sign is used in the accounting.
-/

noncomputable section
namespace Distinctions.Autonomy.Repair
open FiniteProbInfo Finset

/-- Average over left/right and no mark/mark for a given sign product s. -/
def pulse (s L R : ℝ) : ℝ := (L * (-s) + (1-L)*s + R*s + (1-R)*(-s)) / 2

theorem pulse_eq (s L R : ℝ) : pulse s L R = s * (R-L) := by unfold pulse; ring

theorem reversed (s L R : ℝ) : pulse s R L = -pulse s L R := by
  rw [pulse_eq, pulse_eq]
  ring

variable {Ω : Type*} [Fintype Ω]

structure PairLaw (Ω : Type*) [Fintype Ω] where
  law : Law Ω
  sign : Ω → ℝ
  left : Ω → ℝ
  right : Ω → ℝ
  signs : ∀ i, sign i = 1 ∨ sign i = -1
  leftProb : ∀ i, left i ∈ Set.Icc (0:ℝ) 1
  rightProb : ∀ i, right i ∈ Set.Icc (0:ℝ) 1

def PairLaw.stat (p : PairLaw Ω) :=
  p.law.mean fun i => p.sign i * (p.right i - p.left i)

def PairLaw.output (p : PairLaw Ω) :=
  p.law.mean fun i => pulse (p.sign i) (p.left i) (p.right i)

theorem mean_pulse (p : PairLaw Ω) : p.output = p.stat :=
  p.law.mean_congr fun _ => pulse_eq _ _ _

/-- Gain selects the reversible display. Loss selects the driven display. -/
theorem feedback (rev driven : PairLaw Ω) (hz : rev.stat = 0) (gain : Bool) :
    (if gain then rev else driven).output = if gain then 0 else driven.stat := by
  cases gain <;> simp [mean_pulse, hz]

def chance (μ s : ℝ) := (1 + μ*s) / 2

theorem tracking_optimal {μ s : ℝ} (hμ : 0 ≤ μ) (hs : s ≤ 1) :
    chance μ s ≤ chance μ 1 := by
  unfold chance
  nlinarith

/-- Gains following losses use the downcrossings from the next level, U+1. -/
theorem interior_iff {ℓ m prev U : ℝ} (hm : m < 1) :
    U ≤ chance ℓ 1 * prev + chance m 1 * (U+1) ↔
    U ≤ ((1+ℓ)*prev + 1+m) / (1-m) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-m)]
  unfold chance
  constructor <;> intro h <;> linarith

/-- The cap receives reflected gains and one initial fair encounter. -/
theorem cap_iff {ℓ prev U : ℝ} (hl : ℓ < 1) :
    U ≤ chance ℓ 1 * (prev+U) + 1/2 ↔ U ≤ ((1+ℓ)*prev + 1) / (1-ℓ) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-ℓ)]
  unfold chance
  constructor <;> intro h <;> linarith

def up (ℓ m : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => ((1+ℓ)*up ℓ m i + 1+m) / (1-m)

def cap (ℓ prev : ℝ) := ((1+ℓ)*prev + 1) / (1-ℓ)

/-- n counts interior live levels, so B = n + 1. The cap gain counts once. -/
def lifetime (n : ℕ) (U : ℕ → ℝ) (top : ℝ) :=
  (n:ℝ) + 1 + 2 * (∑ i ∈ range n, U (i+1)) + top

def Admissible (ℓ m : ℝ) (n : ℕ) (U : ℕ → ℝ) (top : ℝ) : Prop :=
  U 0 = 0 ∧
  (∀ i < n, U (i+1) ≤ chance ℓ 1 * U i + chance m 1 * (U (i+1)+1)) ∧
  top ≤ chance ℓ 1 * (U n + top) + 1/2

theorem tracking_attains {ℓ m : ℝ} (hl : ℓ < 1) (hm : m < 1) (n : ℕ) :
    Admissible ℓ m n (up ℓ m) (cap ℓ (up ℓ m n)) :=
  ⟨rfl, fun _ _ => (interior_iff hm).mpr le_rfl, (cap_iff hl).mpr le_rfl⟩

theorem lifetime_bound {ℓ m top : ℝ} {n : ℕ} {U : ℕ → ℝ}
    (hl : 0 ≤ ℓ) (hl' : ℓ < 1) (hm : m < 1) (h : Admissible ℓ m n U top) :
    lifetime n U top ≤ lifetime n (up ℓ m) (cap ℓ (up ℓ m n)) := by
  have hi (i : ℕ) (hi : i ≤ n) : U i ≤ up ℓ m i := by
    induction i with
    | zero => exact le_of_eq h.1
    | succ i ih =>
      refine ((interior_iff hm).mp (h.2.1 i hi)).trans ?_
      rw [up]
      exact div_le_div_of_nonneg_right (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)) le_rfl) le_rfl) (by linarith)
  have ht : top ≤ cap ℓ (up ℓ m n) :=
    ((cap_iff hl').mp h.2.2).trans (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (hi n le_rfl) (by linarith)) le_rfl) (by linarith))
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i h => hi _ (mem_range.mp h)) (by norm_num))) ht

/-- The parity rule has alignment −1 after an upward move and +1 after a
loss or a reflected gain. These are equalities of visit counts. -/
def Alternates (ℓ m : ℝ) (n : ℕ) (U : ℕ → ℝ) (top : ℝ) : Prop :=
  U 0 = 0 ∧
  (∀ i < n, U (i+1) = chance ℓ (-1) * U i + chance m 1 * (U (i+1)+1)) ∧
  top = chance ℓ (-1) * U n + chance ℓ 1 * top + 1/2

theorem parity_attains {ℓ m : ℝ} (hl : ℓ < 1) (hm : m < 1) (n : ℕ) :
    Alternates ℓ m n (up (-ℓ) m) (up (-ℓ) m n + 1 / (1-ℓ)) := by
  have h₁ : 1-ℓ ≠ 0 := by linarith
  have h₂ : 1-m ≠ 0 := by linarith
  refine ⟨rfl, fun i _ => ?_, ?_⟩
  · rw [up]
    unfold chance
    field_simp
    ring
  · unfold chance
    field_simp
    ring

/-- The last gain selects a mode with mean zero. Therefore the parity rule
ties the upper bound for all admissible counts, at every capacity. -/
theorem zero_value (rev driven : PairLaw Ω) (hz : rev.stat = 0) (hm : driven.stat < 1)
    (n : ℕ) :
    ∃ U top, Alternates rev.output driven.output n U top ∧
      Admissible rev.output driven.output n U top ∧
      ∀ V t, Admissible rev.output driven.output n V t → lifetime n V t ≤ lifetime n U top := by
  rw [mean_pulse, mean_pulse, hz]
  refine ⟨up 0 driven.stat, cap 0 (up 0 driven.stat n), ?_,
    tracking_attains zero_lt_one hm n, fun _ _ h => lifetime_bound le_rfl zero_lt_one hm h⟩
  simpa [cap] using parity_attains zero_lt_one hm n

/-- The finite sum of mean durations needs no within-pair independence. -/
theorem elapsed_time {ι : Type*} [Fintype ι] (duration started : ι → ℝ) (G τ : ℝ)
    (hcount : ∑ i, started i = τ - 1)
    (hcycle : ∀ i, duration i = started i * (2/G)) :
    ∑ i, duration i = 2 * (τ-1) / G := by
  simp_rw [hcycle]
  rw [← sum_mul, hcount]
  ring

end Distinctions.Autonomy.Repair
