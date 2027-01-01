module

public import Alternating
public import Separation
public import Sharp

@[expose] public section

/-!
# Long cycles distinguish a quantum shuffle from uniform

Gerhardt and Watrous, "Continuous-time quantum walks on the symmetric
group", arXiv:quant-ph/0305182, §4. The time average exists and its
total variation distance from uniform tends to one. The same conclusion
holds for any sequence of single measurement times or positive averaging
horizons. The alphabet, the weights and the observation can vary with n.

The eigenvalue expansion used for existence of the limit comes from
the finite Hermitian spectral theorem. The separation proof itself uses
signed characters of stabilizers directly, without an assumed character
table, an assumed orthogonality relation or a counting oracle.
-/

open Equiv Finset Filter Topology
open scoped Nat
noncomputable section
namespace ShuffleWalk

/-- A classical family from the original question. For example,
taking τ n = {2} gives transposition adjacency for every n ≥ 2.
Cycle type omits fixed points in Mathlib. -/
def classWeight (τ : Multiset ℕ) (μ : Multiset ℕ) : ℝ := if μ = τ then 1 else 0

/-- The full continuous-time conclusion for arbitrary real class weights.
The first limit is in averaging time at fixed n. The other two are in
deck size. The even law is extended by zero to the full group. -/
theorem gerhardt_watrous (f : ℕ → Multiset ℕ → ℝ) :
    (∀ (n : ℕ) (g : Perm (Fin n)),
      Tendsto (fun T : ℝ => avgProb (kernel (f n)) T g)
        atTop (𝓝 (limitProb (kernel (f n)) g))) ∧
    Tendsto (fun n => tv (limitProb (kernel (f n))) (uniform (Perm (Fin n))))
      atTop (𝓝 1) ∧
    Tendsto (fun n => tv (limitProb (kernel (f n))) (evenUniform (Fin n)))
      atTop (𝓝 1) := by
  refine ⟨fun n g => law_limit (f n) g, uniform_limit f (fun _ => .limit), ?_⟩
  exact separation_limit f (fun _ => .limit) (fun n => evenUniform (Fin n))
    (fun _ => evenUniform_sum _) (fun _ => evenUniform_nonneg _) (fun _ => evenUniform_le _)

/-- Direct specialization to adjacency matrices of conjugacy classes. -/
theorem conjugacy_class_walk (τ : ℕ → Multiset ℕ) :
    Tendsto (fun n => tv (limitProb (kernel (classWeight (τ n)))) (uniform (Perm (Fin n))))
      atTop (𝓝 1) ∧
    Tendsto (fun n => tv (limitProb (kernel (classWeight (τ n)))) (evenUniform (Fin n)))
      atTop (𝓝 1) :=
  (gerhardt_watrous fun n => classWeight (τ n)).2

/-- Single times can be chosen adversarially and the launch can be any
point of the group. The comparison law here is uniform on the full group. -/
theorem every_time (f : ℕ → Multiset ℕ → ℝ) (t : ℕ → ℝ)
    (a : (n : ℕ) → Perm (Fin n)) :
    Tendsto (fun n => tv (fun g => ‖evolution (kernel (f n)) (t n) g (a n)‖ ^ 2)
      (uniform (Perm (Fin n)))) atTop (𝓝 1) := by
  apply (uniform_limit f (fun n => .instant (t n))).congr'
  exact Eventually.of_forall fun n =>
    (tv_from (kernel (f n)) (t n) (uniform _) (a n)).symm

/-- Even the best possible measurement time fails. The infimum need
not be attained. The same conclusion holds for any point launch. -/
theorem best_time (f : ℕ → Multiset ℕ → ℝ) (a : (n : ℕ) → Perm (Fin n)) :
    Tendsto (fun n => ⨅ t : ℝ,
      tv (fun g => ‖evolution (kernel (f n)) t g (a n)‖ ^ 2) (uniform (Perm (Fin n))))
      atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr⟩ := exists_nat_one_div_lt hε
  apply eventually_atTop.mpr
  refine ⟨1600*(r+1)^2, fun n hn => ?_⟩
  let d := fun t : ℝ => tv (fun g => ‖evolution (kernel (f n)) t g (a n)‖ ^ 2)
    (uniform (Perm (Fin n)))
  have hd (t : ℝ) : d t = tv (law (f n) (.instant t)) (uniform (Perm (Fin n))) :=
    tv_from (kernel (f n)) t (uniform _) (a n)
  have lo : 1 - 1 / ((r : ℝ) + 1) ≤ ⨅ t, d t := by
    apply le_ciInf
    intro t
    rw [hd]
    have b := separation (f n) (.instant t) (uniform (Perm (Fin n))) (uniform_sum _)
      (fun g => le_mul_of_one_le_left (uniform_nonneg _ g) (by norm_num))
      (r+1) (by omega) (by simpa only [Fintype.card_fin] using hn)
    simpa only [Nat.cast_add, Nat.cast_one] using b
  have hi : (⨅ t, d t) ≤ 1 := by
    apply ciInf_le_of_le _ (0 : ℝ)
    · rw [hd]
      exact tv_le_one _ _ (law_sum _ _) (uniform_sum _) (law_nonneg _ _) (uniform_nonneg _)
    · refine ⟨0, ?_⟩
      rintro _ ⟨t,rfl⟩
      exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  change dist (⨅ t, d t) 1 < ε
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi)]
  linarith only [hr, lo]

/-- An arbitrarily chosen positive averaging horizon for each size. -/
theorem every_horizon (f : ℕ → Multiset ℕ → ℝ) (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) :
    Tendsto (fun n => tv (avgProb (kernel (f n)) (T n)) (uniform (Perm (Fin n))))
      atTop (𝓝 1) :=
  uniform_limit f (fun n => .interval (T n) (hT n))

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The entries for a class generator are exactly the adjacency
indicators, for any choice of representative. -/
theorem class_adjacency (σ x y : Perm A) [Decidable (IsConj (x⁻¹ * y) σ)] :
    hamiltonian (kernel (classWeight σ.cycleType)) x y =
      if IsConj (x⁻¹ * y) σ then 1 else 0 := by
  by_cases h : IsConj (x⁻¹ * y) σ
  · rw [ite_eq_left h]
    simp [hamiltonian, kernel, classWeight, Perm.isConj_iff_cycleType_eq.mp h]
  · rw [ite_eq_right h]
    simp [hamiltonian, kernel, classWeight, mt Perm.isConj_iff_cycleType_eq.mpr h]

/-- The square-root cutoff from the paper, with an explicit exponential
term from the signed-character proof. The cycle test is the same for
all three observations. -/
theorem six_sqrt (f : Multiset ℕ → ℝ) (o : Observation)
    (K : ℕ) (h : 36 * Fintype.card A ≤ K^2) :
    1 - 7 * ((K : ℝ) + 7) / 4 * (Real.exp 1 ^ 2 / 9)^(K+1) -
        1 / ((Fintype.card A / K)! : ℝ) ≤ tv (law f o) (uniform (Perm A)) := by
  have hu := short_factorial_prob K A
  rw [← uniform_event] at hu
  exact (sub_le_sub (sub_le_sub_left (tail_sharp _ _ h) 1) hu).trans
    (comparison_uniform f o K)

/-- Two error probabilities for one test on the actual symmetric group.
The only input about the alphabet is its size. -/
theorem thousand_errors (f : Multiset ℕ → ℝ) (o : Observation)
    (hA : Fintype.card A = 1000) :
    (∑ g ∈ (short 190 A)ᶜ, law f o g) ≤ 1 / 10^20 ∧
    (∑ g ∈ short 190 A, uniform (Perm A) g) ≤ 175095 / 10^9 := by
  constructor
  · exact (walk_long f o 190).trans (by rw [hA]; exact tail_1000)
  · rw [uniform_event, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (by norm_num), mul_comm]
    exact_mod_cast short_thousand A hA

/-- One thousand letters, arbitrary real class weights, concrete TV bound.
No input count, recurrence, spectral data or representation hypotheses. -/
theorem thousand_cards (f : Multiset ℕ → ℝ) (o : Observation) :
    (999824904 : ℝ) / 10^9 < tv (law f o) (uniform (Perm (Fin 1000))) := by
  have ht := thousand_errors f o (Fintype.card_fin 1000)
  have hp := ((short 190 (Fin 1000)).sum_add_sum_compl (law f o)).trans (law_sum f o)
  apply lt_of_lt_of_le _ (tv_event _ _ (law_sum f o) (uniform_sum _) (short 190 (Fin 1000)))
  linarith only [ht.1, ht.2, hp]

end ShuffleWalk
