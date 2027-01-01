module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scale comparisons along a sequence of local contractions

The step T n takes data at n+1 back to the frame at n. The composed map is
a mathematical comparison. No physical implementation of the composite is assumed.
All results hold for arbitrary real or complex pre-inner product spaces.
-/

open RCLike Filter
open scoped InnerProductSpace
namespace Distinctions.Chain

section Metric
variable {E : Type*} [PseudoMetricSpace E]
variable (x : ℕ → E) (T : ℕ → E → E)

/-- Pull a record from scale N+k into frame N. -/
def pull (N : ℕ) : ℕ → E → E
  | 0 => id
  | k+1 => fun y => pull N k (T (N+k) y)

/-- The only discrepancies measured are between consecutive scales. -/
def gap (i : ℕ) : ℝ := dist (x i) (T i (x (i+1)))

/-- Nonexpansive transport of a discrepancy never increases its size. -/
theorem pull_nonexpansive (h : ∀ i u v, dist (T i u) (T i v) ≤ dist u v)
    (N k : ℕ) (u v : E) : dist (pull T N k u) (pull T N k v) ≤ dist u v := by
  induction k generalizing u v with
  | zero => exact le_rfl
  | succ k ih => exact (ih (T (N+k) u) (T (N+k) v)).trans (h (N+k) u v)

/-- Every finite comparison has a purely local upper bound. -/
theorem path_bound (h : ∀ i u v, dist (T i u) (T i v) ≤ dist u v)
    (N k : ℕ) :
    dist (x N) (pull T N k (x (N+k))) ≤ ∑ i ∈ Finset.range k, gap x T (i+N) := by
  induction k with
  | zero => simp [pull]
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_comm k N]
    refine (dist_triangle _ (pull T N k (x (N+k))) _).trans (add_le_add ih ?_)
    exact pull_nonexpansive T h N k (x (N+k)) (T (N+k) (x (N+k+1)))

end Metric

section Inner
variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem reference_bound (u v : E) {D : ℝ} (hd : dist u v ≤ D) :
    ‖u‖ * (‖u‖ - D) ≤ re ⟪u,v⟫_𝕜 := by
  rw [dist_eq_norm_sub] at hd
  have hh := (re_inner_le_norm (𝕜 := 𝕜) u (u-v)).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  rw [inner_sub_right, map_sub, inner_self_eq_norm_sq] at hh
  linarith

variable (x : ℕ → E) (T : ℕ → E → E)

/-- A single fixed reference works on every finite prefix with this explicit margin. -/
theorem prefix_reference (h : ∀ i u v, dist (T i u) (T i v) ≤ dist u v)
    (N k : ℕ) {D : ℝ} (hd : ∑ i ∈ Finset.range k, gap x T (i+N) ≤ D) :
    ‖x N‖ * (‖x N‖ - D) ≤ re ⟪x N, pull T N k (x (N+k))⟫_𝕜 :=
  reference_bound _ _ ((path_bound x T h N k).trans hd)

/-- A tail with less drift than the anchor norm yields one positive uniform bound. -/
theorem tail_reference (h : ∀ i u v, dist (T i u) (T i v) ≤ dist u v)
    (N : ℕ) (hs : Summable (fun i => gap x T (i+N)))
    (hd : (∑' i, gap x T (i+N)) < ‖x N‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ re ⟪x N, pull T N k (x (N+k))⟫_𝕜 := by
  have hf : ∀ k, ∑ i ∈ Finset.range k, gap x T (i+N) ≤ ∑' i, gap x T (i+N) :=
    fun k => hs.sum_le_tsum (Finset.range k) (fun _ _ => dist_nonneg)
  have hz : 0 ≤ ∑' i, gap x T (i+N) := by simpa using hf 0
  exact ⟨_, mul_pos (lt_of_le_of_lt hz hd) (sub_pos.mpr hd),
    fun k => prefix_reference x T h N k (hf k)⟩

/-- Summability plus nonvanishing on a subsequence suffices to find a fixed reference. -/
theorem fixed_reference (h : ∀ i u v, dist (T i u) (T i v) ≤ dist u v)
    (hs : Summable (gap x T)) {m : ℝ} (hm : 0 < m)
    (hp : ∀ n, ∃ N ≥ n, m ≤ ‖x N‖) :
    ∃ N : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ re ⟪x N, pull T N k (x (N+k))⟫_𝕜 := by
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((tendsto_sum_nat_add (gap x T)).eventually (gt_mem_nhds hm))
  obtain ⟨N, hN, hv⟩ := hp n
  exact ⟨N, tail_reference x T h N ((summable_nat_add_iff N).2 hs)
    (lt_of_lt_of_le (hn N hN) hv)⟩

/-- Recover a signed cross term from the three energy readings. -/
theorem polarization (u v : E) :
    ‖u+v‖^2 - ‖u‖^2 - ‖v‖^2 = 2 * re ⟪u,v⟫_𝕜 := by
  rw [norm_add_sq (𝕜 := 𝕜)]
  ring

include 𝕜 in
/-- Chord length from that same signed cross term. -/
theorem chord (u v : E) :
    dist u v ^ 2 = ‖u‖^2 + ‖v‖^2 - (‖u+v‖^2 - ‖u‖^2 - ‖v‖^2) := by
  rw [polarization (𝕜 := 𝕜), dist_eq_norm_sub, norm_sub_sq (𝕜 := 𝕜)]
  ring

end Inner

open scoped Topology
section Gauges
/-- Finite directed accumulation. Neither symmetry of costs nor an inverse is needed. -/
theorem telescope (f d : ℕ → ℝ) (step : ∀ i, f i ≤ f (i+1) + d i)
    (N k : ℕ) : f N ≤ f (k+N) + ∑ i ∈ Finset.range k, d (i+N) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.succ_add]
    have h := step (k+N)
    rw [Nat.succ_eq_add_one]
    linarith

/-- The same summable step budget applies at every cut j. The two limits
are taken in order, first along scales for fixed j, then along cuts for fixed N. -/
theorem residual_bound (F : ℕ → ℕ → ℝ) (d : ℕ → ℝ)
    (step : ∀ j i, F j i ≤ F j (i+1) + d i)
    (hvanish : ∀ j, Tendsto (F j) atTop (𝓝 0))
    (N : ℕ) {r : ℝ} (hcut : Tendsto (fun j => F j N) atTop (𝓝 r))
    (hs : Summable (fun i => d (i+N))) :
    r ≤ ∑' i, d (i+N) := by
  refine le_of_tendsto hcut (Eventually.of_forall fun j => ?_)
  have a := (tendsto_add_atTop_iff_nat N).mpr (hvanish j)
  have b := a.add hs.hasSum.tendsto_sum_nat
  rw [zero_add] at b
  exact ge_of_tendsto b (Eventually.of_forall (telescope (F j) d (step j) N))

variable {E : Type*} [SeminormedAddCommGroup E]
variable (x : ℕ → E) (T : ℕ → E → E)

/-- A local gauge can increase by at most err under a comparison.
A projection complement norm is one such gauge when the comparison commutes
with the projection and contracts the norm. Only the tested inputs matter. -/
theorem local_step (F : ℕ → E → ℝ) (err : ℕ → ℝ)
    (lip : ∀ j u v, F j u - F j v ≤ dist u v)
    (defect : ∀ j i, F j (T i (x (i+1))) ≤ F j (x (i+1)) + err i) :
    ∀ j i, F j (x i) ≤ F j (x (i+1)) + (gap x T i + err i) := by
  intro j i
  unfold gap
  linarith [lip j (x i) (T i (x (i+1))), defect j i]

/-- Quantitative lower bound for the selected component. For the spectral
application, use F j v = ‖v - Q_j v‖ and Z the joint atom. The three analytic
properties (gauge, scale localization, and fixed-vector cutoff convergence)
are hypotheses. There is no invocation of a spectral classification here. -/
theorem atom_bound (F : ℕ → E → ℝ) (Z : E → E) (err : ℕ → ℝ)
    (lip : ∀ j u v, F j u - F j v ≤ dist u v)
    (defect : ∀ j i, F j (T i (x (i+1))) ≤ F j (x (i+1)) + err i)
    (hvanish : ∀ j, Tendsto (fun i => F j (x i)) atTop (𝓝 0))
    (N : ℕ) (hcut : Tendsto (fun j => F j (x N)) atTop (𝓝 ‖x N - Z (x N)‖))
    (hs : Summable (fun i => gap x T (i+N) + err (i+N))) :
    ‖x N‖ - (∑' i, (gap x T (i+N) + err (i+N))) ≤ ‖Z (x N)‖ := by
  have h := residual_bound (fun j i => F j (x i)) (fun i => gap x T i + err i)
    (local_step x T F err lip defect) hvanish N hcut hs
  linarith [norm_sub_norm_le (x N) (Z (x N))]

/-- No lower bound on the signal is needed for asymptotic purity.
A pure zero signal remains possible. -/
theorem purity (F : ℕ → E → ℝ) (Z : E → E) (err : ℕ → ℝ)
    (lip : ∀ j u v, F j u - F j v ≤ dist u v)
    (defect : ∀ j i, F j (T i (x (i+1))) ≤ F j (x (i+1)) + err i)
    (hvanish : ∀ j, Tendsto (fun i => F j (x i)) atTop (𝓝 0))
    (hcut : ∀ N, Tendsto (fun j => F j (x N)) atTop (𝓝 ‖x N - Z (x N)‖))
    (hs : Summable (fun i => gap x T i + err i)) :
    Tendsto (fun N => ‖x N - Z (x N)‖) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_sum_nat_add (fun i => gap x T i + err i))
    (fun _ => norm_nonneg _) (fun N => ?_)
  exact residual_bound (fun j i => F j (x i)) (fun i => gap x T i + err i)
    (local_step x T F err lip defect) hvanish N (hcut N) ((summable_nat_add_iff N).2 hs)

/-- A concrete check of the Lipschitz and monotonicity hypotheses for an
additive contractive complement P which intertwines a comparison U. -/
theorem complement (P U : E → E)
    (sub : ∀ u v, P (u-v) = P u - P v) (hp : ∀ u, ‖P u‖ ≤ ‖u‖)
    (hu : ∀ u, ‖U u‖ ≤ ‖u‖) (comm : ∀ u, P (U u) = U (P u)) :
    (∀ u v, ‖P u‖ - ‖P v‖ ≤ dist u v) ∧ (∀ u, ‖P (U u)‖ ≤ ‖P u‖) := by
  constructor
  · intro u v
    rw [dist_eq_norm_sub]
    exact (norm_sub_norm_le (P u) (P v)).trans (by rw [← sub]; exact hp (u-v))
  · intro u
    rw [comm]
    exact hu (P u)

end Gauges
end Distinctions.Chain
