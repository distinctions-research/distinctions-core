module

public import Distinctions.Observer.SustainEcho
public import Distinctions.Observer.SustainEchoSupply
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-!
# How much organization does a quiet transverse supply require?

Average over a finite batch of distinct arrivals. Only the two average
lane densities are fixed. Dependence between dates and with the work
is allowed. The finite cost curve is exact at each double frequency.
-/

noncomputable section
namespace Distinctions.Observer.SustainEcho.Supply

open Real EncounterEntropy Filter
open scoped Topology

abbrev Pair := Bool × Bool

/-- One-third occupancy on each lane, with double probability b. -/
def profile (b : ℝ) : Pair → ℝ
  | (false,false) => 1/3 + b
  | (true,true) => b
  | _ => 1/3 - b

def arrivals (b : ℝ) (lo : 0 ≤ b) (hi : b ≤ 1/3) : Law Pair where
  p := profile b
  nonneg := by
    rintro ⟨x,y⟩
    cases x <;> cases y <;> simp only [profile] <;> linarith
  total := by simp [Fintype.sum_prod_type, Fintype.sum_bool, profile]; ring

/-- Two independent Bernoulli(1/3) bits. -/
def baseline := arrivals (1/9) (by norm_num) (by norm_num)

theorem benchmark (x y : Bool) :
    baseline.p (x,y) = (if x then 1/3 else 2/3) * (if y then 1/3 else 2/3) := by
  cases x <;> cases y <;> norm_num [baseline, arrivals, profile]

theorem full : ∀ a, 0 < baseline.p a := by
  rintro ⟨x,y⟩
  cases x <;> cases y <;> norm_num [benchmark]

/-- A price in bits, evaluated against the independent-lane reference. -/
def price (b : ℝ) := divergence (profile b) baseline.p / log 2

theorem continuous_price : Continuous price := by
  have cont (a : Pair) : Continuous fun b => profile b a := by
    rcases a with ⟨x,y⟩
    cases x <;> cases y <;> simp only [profile] <;> fun_prop
  change Continuous (fun b => divergence (profile b) baseline.p / log 2)
  simp only [cross _ _ full, entropy, neg_neg]
  apply Continuous.div_const
  apply Continuous.sub
  · exact continuous_finset_sum _ fun i _ => continuous_mul_log.comp (cont i)
  · exact continuous_finset_sum _ fun i _ => (cont i).mul continuous_const

/-- 2 h₂(1/3) − log₂(3), simplified. -/
theorem quiet_price : price 0 = log 3 / log 2 - 4/3 := by
  have two : 0 < log 2 := log_pos (by norm_num)
  have l4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  unfold price
  rw [cross _ _ full, entropy, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, profile, benchmark, if_true, Bool.false_eq_true, if_false,
    add_zero, sub_zero, zero_mul]
  rw [show (2/3 : ℝ) * (2/3) = 4/(3^2) by norm_num,
    show (1/3 : ℝ) * (2/3) = 2/(3^2) by norm_num,
    show (2/3 : ℝ) * (1/3) = 2/(3^2) by norm_num]
  rw [log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0), log_one,
    log_div (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (3 : ℝ)^2 ≠ 0),
    log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ)^2 ≠ 0), l4, log_pow]
  push_cast
  field_simp
  ring

structure Batch where
  size : ℕ
  pos : 0 < size
  joint : Law (Fin size → Pair)
  pair : Law Pair
  avg : Average joint pair
  first : pair.p (true,false) + pair.p (true,true) = 1/3
  second : pair.p (false,true) + pair.p (true,true) = 1/3

namespace Batch

variable (B : Batch)

def doubles := B.pair.p (true,true)

theorem determined : B.pair.p = profile B.doubles := by
  have total := B.pair.total
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at total
  funext ⟨x,y⟩
  cases x <;> cases y <;> simp only [profile, doubles] <;>
    linarith [B.first, B.second]

def rate := divergence B.joint.p (independent baseline B.size).p / B.size / log 2

theorem finite_bound : price B.doubles ≤ B.rate := by
  unfold price rate
  rw [← B.determined]
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1 : ℝ) < 2)).le
  apply (le_div_iff₀ (Nat.cast_pos.mpr B.pos)).mpr
  rw [mul_comm]
  exact lower _ B.pair _ B.avg full

end Batch

/-- Independent draws realize the finite lower bound at every feasible b.
This is a statement about supply entropy, before any dynamical constraint. -/
def productBatch (m : ℕ) (pos : 0 < m) (b : ℝ) (lo : 0 ≤ b) (hi : b ≤ 1/3) : Batch where
  size := m
  pos := pos
  joint := independent (arrivals b lo hi) m
  pair := arrivals b lo hi
  avg := independent_average _
  first := by simp [arrivals, profile]
  second := by simp [arrivals, profile]

theorem sharp (m : ℕ) (pos : 0 < m) (b : ℝ) (lo : 0 ≤ b) (hi : b ≤ 1/3) :
    (productBatch m pos b lo hi).rate = price b := by
  simp only [Batch.rate, productBatch, attained _ _ m full,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr pos : (0 : ℝ) < m).ne']
  rfl


/-- A uniform sample from the crossings can be correlated with the arriving
material. Its transverse marginal must equal the batch's average pair law. -/
structure Crossing (B : Batch) where
  Ω : Type
  finite : Fintype Ω
  sample : @Law Ω finite
  input : Ω → Quad
  marginal : ∀ f : Pair → ℝ,
    (∑ w, sample.p w * f ((input w).a, (input w).b)) = ∑ a, B.pair.p a * f a

def horizontal (q : Quad) : ℝ := q.l.toNat + (q.r.toNat : ℝ)

def traffic (q : Quad) := (horizontal q + horizontal (emit q)) / 2

def double (a : Pair) : ℝ := if a.1 && a.2 then 1 else 0

/-- A double either creates two horizontal bits or leaves at least one
horizontal bit present on both sides of the crossing. -/
theorem gate_bound (q : Quad) : double (q.a,q.b) ≤ traffic q := by
  rcases q with ⟨l,r,a,b⟩
  cases l <;> cases r <;> cases a <;> cases b <;>
    norm_num [traffic, horizontal, double, emit]

attribute [local instance] Crossing.finite

def Crossing.activity {B : Batch} (c : Crossing B) :=
  ∑ w, c.sample.p w * traffic (c.input w)

theorem Crossing.budget {B : Batch} (c : Crossing B) :
    B.doubles ≤ c.activity := by
  have h := c.marginal double
  have k : (∑ a, B.pair.p a * double a) = B.doubles := by
    simp [Fintype.sum_prod_type, Fintype.sum_bool, double, Batch.doubles]
  rw [← k, ← h]
  exact Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (gate_bound (c.input w)) (c.sample.nonneg w)

/-- Eventual lower bound, equivalently the liminf statement. No assumption
of stationarity, growing size or independence between batches is required. -/
theorem quiet_bound (B : ℕ → Batch) (c : ∀ n, Crossing (B n))
    (quiet : Tendsto (fun n => (c n).activity) atTop (𝓝 0))
    (a : ℝ) (ha : a < log 3 / log 2 - 4/3) :
    ∀ᶠ n in atTop, a < (B n).rate := by
  have h : Tendsto (fun n => (B n).doubles) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds quiet
      (fun n => (B n).pair.nonneg _) (fun n => (c n).budget)
  rw [← quiet_price] at ha
  have lim := (continuous_price.tendsto 0).comp h
  exact (lim.eventually (lt_mem_nhds ha)).mono fun n hn =>
    lt_of_lt_of_le hn (B n).finite_bound


theorem Batch.positive_without_doubles (B : Batch) (h : B.doubles = 0) :
    0 < B.rate := by
  apply lt_of_lt_of_le _ B.finite_bound
  rw [price, ← B.determined]
  apply div_pos _ (log_pos (by norm_num))
  refine residual_pos _ _ (fun a _ => full a) ?_
  intro ne
  have q : B.pair.p (true,true) = 1/3 * (1/3) := by rw [ne, benchmark]; rfl
  rw [← show B.doubles = B.pair.p (true,true) by rfl, h] at q
  norm_num at q

/-- Exact equality is rigid at every size. At zero doubles the unique
minimizer consists of independent draws uniform on 00, 01 and 10. -/
theorem Batch.rigidity (B : Batch) :
    B.rate = price B.doubles ↔ B.joint.p = (independent B.pair B.size).p := by
  unfold Batch.rate price
  have two : 0 < log 2 := log_pos (by norm_num)
  rw [← B.determined, div_left_inj' two.ne', div_eq_iff (Nat.cast_pos.mpr B.pos).ne',
    mul_comm _ (B.size : ℝ), equality_iff _ _ _ B.avg full]

end Distinctions.Observer.SustainEcho.Supply
