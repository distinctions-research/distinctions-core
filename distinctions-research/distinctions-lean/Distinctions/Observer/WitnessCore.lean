module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The reversible part of a repeated experiment

A compact metric space, one nonexpanding map and no linear structure.
Subtract the dates of two uniformly close powers. On points with
arbitrarily long pasts, the resulting powers return to the identity.
-/
namespace Distinctions.Observer.Witness.Core
open Filter Topology Metric BoundedContinuousFunction
noncomputable section
variable {X : Type} [MetricSpace X] (T : X → X)

def permanent (x : X) : Prop := ∀ m : ℕ, x ∈ Set.range T^[m]

variable {T} (h : LipschitzWith 1 T)
include h

theorem contract (m : ℕ) (x y : X) : dist (T^[m] x) (T^[m] y) ≤ dist x y := by
  simpa using (h.iterate m).dist_le_mul x y

theorem decreasing (x y : X) : Antitone (fun m : ℕ => dist (T^[m] x) (T^[m] y)) := by
  intro i j le
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  dsimp only
  rw [add_comm i d, Function.iterate_add_apply, Function.iterate_add_apply]
  exact contract h d _ _

variable [CompactSpace X]

def power (m : ℕ) : X →ᵇ X :=
  mkOfCompact ⟨T^[m], (h.iterate m).continuous⟩

theorem select (q : ℕ → ℕ) :
    ∃ P : X →ᵇ X, ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun j => power h (q (k j))) atTop (𝓝 P) := by
  let R := Set.range (power h)
  have compact : IsCompact (closure R) := by
    apply arzela_ascoli Set.univ isCompact_univ _ (fun _ _ _ => Set.mem_univ _)
    intro x
    rw [Metric.equicontinuousAt_iff_pair]
    intro e he
    refine ⟨ball x (e/2), ball_mem_nhds _ (by linarith), ?_⟩
    rintro y hy z hz ⟨_, m, rfl⟩
    apply lt_of_le_of_lt (contract h m y z)
    rw [mem_ball] at hy hz
    linarith [dist_triangle y x z, dist_comm x z]
  obtain ⟨P,_,k,hk,hp⟩ := compact.tendsto_subseq
    (x := fun i => power h (q i)) (fun i => subset_closure ⟨q i,rfl⟩)
  exact ⟨P,k,hk,hp⟩

theorem gaps :
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      ∀ x, permanent T x → Tendsto (fun i => T^[q i] x) atTop (𝓝 x) := by
  obtain ⟨P,k,hk,lim⟩ := select h id
  change Tendsto (fun i => power h (k i)) atTop (𝓝 P) at lim
  let q (i : ℕ) := k (i+i) - k i
  have large (i : ℕ) : i ≤ q i := by
    unfold q
    have := hk.add_le_nat i i
    omega
  refine ⟨q, tendsto_atTop_mono large tendsto_id, ?_⟩
  intro x hx
  have twice : Tendsto (fun i : ℕ => i+i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i i) tendsto_id
  have small := (lim.comp twice).dist lim
  rw [dist_self] at small
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) small
  obtain ⟨z,rfl⟩ := hx (k i)
  rw [← Function.iterate_add_apply, show q i + k i = k (i+i) from
    Nat.sub_add_cancel (hk.monotone (Nat.le_add_right i i))]
  exact dist_coe_le_dist (f := power h (k (i+i))) (g := power h (k i)) z

omit h [CompactSpace X] in
structure Return (T : X → X) where
  P : X →ᵇ X
  q : ℕ → ℕ
  late : Tendsto q atTop atTop
  limit : TendstoUniformly (fun i => T^[q i]) P atTop
  fixes : ∀ x, permanent T x → P x = x

theorem exists_return : Nonempty (Return T) := by
  obtain ⟨q,late,back⟩ := gaps h
  obtain ⟨P,k,hk,lim⟩ := select h q
  have uniform : TendstoUniformly (fun i => T^[q (k i)]) P atTop :=
    tendsto_iff_tendstoUniformly.mp lim
  exact ⟨⟨P, q ∘ k, late.comp hk.tendsto_atTop, uniform,
    fun x hx => tendsto_nhds_unique (uniform.tendsto_at x) ((back x hx).comp hk.tendsto_atTop)⟩⟩

variable (R : Return T)
include R

theorem into (x : X) : permanent T (R.P x) := by
  intro m
  apply (isCompact_range (h.iterate m).continuous).isClosed.mem_of_tendsto
    (R.limit.tendsto_at x)
  filter_upwards [R.late.eventually (eventually_ge_atTop m)] with i hi
  exact ⟨T^[R.q i - m] x, by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hi]⟩

theorem projects (x : X) : R.P (R.P x) = R.P x :=
  R.fixes _ (into h R x)

omit [CompactSpace X] in
theorem intertwines (x : X) : R.P (T x) = T (R.P x) := by
  apply tendsto_nhds_unique (R.limit.tendsto_at (T x))
  exact ((h.continuous.tendsto (R.P x)).comp (R.limit.tendsto_at x)).congr
    (fun i => (Function.iterate_succ_apply' T (R.q i) x).symm.trans
      (Function.iterate_succ_apply T (R.q i) x))

omit [CompactSpace X] in
theorem lower (x y : X) (m : ℕ) : dist (R.P x) (R.P y) ≤ dist (T^[m] x) (T^[m] y) := by
  apply le_of_tendsto ((R.limit.tendsto_at x).dist (R.limit.tendsto_at y))
  filter_upwards [R.late.eventually (eventually_ge_atTop m)] with _ ge
  exact decreasing h x y ge

omit [CompactSpace X] in
theorem residual (x y : X) :
    Tendsto (fun m => dist (T^[m] x) (T^[m] y)) atTop (𝓝 (dist (R.P x) (R.P y))) := by
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp
    ((R.limit.tendsto_at x).dist (R.limit.tendsto_at y)) e he).exists
  rw [Real.dist_eq, abs_lt] at hj
  filter_upwards [eventually_ge_atTop (R.q j)] with m hm
  rw [Real.dist_eq, abs_lt]
  have top : dist (T^[R.q j] x) (T^[R.q j] y) - dist (R.P x) (R.P y) < e := hj.2
  have dec := decreasing h x y hm
  dsimp only at dec
  constructor <;> linarith [lower h R x y m]

theorem coalesce (x : X) :
    Tendsto (fun m => dist (T^[m] x) (T^[m] (R.P x))) atTop (𝓝 0) := by
  simpa only [projects h R x, dist_self] using residual h R x (R.P x)

omit [CompactSpace X] in
theorem rigid {x y : X} (a : permanent T x) (b : permanent T y) :
    dist (T x) (T y) = dist x y := by
  have lo := lower h R x y 1
  rw [R.fixes x a, R.fixes y b] at lo
  exact le_antisymm (contract h 1 x y) lo

theorem reversible (x : X) (a : permanent T x) :
    ∃ y, permanent T y ∧ T y = x := by
  obtain ⟨y,e⟩ := a 1
  exact ⟨R.P y, into h R y, by rw [← intertwines h R y, show T y = x from e, R.fixes x a]⟩

theorem unique (S : Return T) (x : X) : R.P x = S.P x := by
  have u := residual h R x (S.P x)
  rw [R.fixes _ (into h S x)] at u
  exact dist_eq_zero.mp (tendsto_nhds_unique u (coalesce h S x))

theorem all_reversible
    (faithful : ∀ x y, Tendsto (fun m => dist (T^[m] x) (T^[m] y)) atTop (𝓝 0) → x = y) :
    Isometry T ∧ Function.Surjective T := by
  have good (x) : permanent T x := by
    have p := into h R x
    rwa [← faithful x _ (coalesce h R x)] at p
  exact ⟨Isometry.of_dist_eq fun x y => rigid h R (good x) (good y), fun x => by
    obtain ⟨y,_,e⟩ := reversible h R x (good x)
    exact ⟨y,e⟩⟩

end
end Distinctions.Observer.Witness.Core
