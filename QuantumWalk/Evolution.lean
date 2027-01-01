module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.UniformSpace.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.Group

@[expose] public section

/-!
# Coherent evolution on a finite group

The Hamiltonian is convolution by a real function. Inversion symmetry makes
it Hermitian. Conjugation invariance makes the two translations symmetries
of its exponential. The start is a point mass at the identity. All sums use
counting measure, so the probability at a point is the squared modulus.
-/

open scoped Matrix ComplexConjugate Topology
open Filter MeasureTheory
noncomputable section
namespace ShuffleWalk

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The class convolution matrix, with the generating-set indicator as a special case. -/
def hamiltonian (f : G → ℝ) : Matrix G G ℂ :=
  Matrix.of fun x y => (f (x⁻¹ * y) : ℂ)

/-- Exact continuous-time evolution. -/
def evolution (f : G → ℝ) (t : ℝ) : Matrix G G ℂ :=
  NormedSpace.exp (((t : ℂ) * Complex.I) • hamiltonian f)

/-- Amplitude from the identity to a specified group element. -/
def amp (f : G → ℝ) (t : ℝ) (x : G) : ℂ := evolution f t x 1

omit [Fintype G] [DecidableEq G] in
theorem hamiltonian_hermitian (f : G → ℝ) (hsymm : ∀ x, f x⁻¹ = f x) :
    (hamiltonian f).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, hamiltonian, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal]
  simpa only [mul_inv_rev, inv_inv] using congrArg Complex.ofReal (hsymm (x⁻¹ * y))

theorem evolution_unitary (f : G → ℝ) (hsymm : ∀ x, f x⁻¹ = f x) (t : ℝ) :
    evolution f t * (evolution f t)ᴴ = 1 := by
  let A := ((t : ℂ) * Complex.I) • hamiltonian f
  have hA : Aᴴ = -A := by
    simp only [A, Matrix.conjTranspose_smul, (hamiltonian_hermitian f hsymm).eq,
      Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_smul]
  change NormedSpace.exp A * (NormedSpace.exp A)ᴴ = 1
  rw [← Matrix.exp_conjTranspose, hA,
    ← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]

open scoped Matrix.Norms.Operator in
set_option backward.isDefEq.respectTransparency false in
private theorem evolution_invariant (f : G → ℝ) (t : ℝ) (e : Equiv.Perm G)
    (h : ∀ x y, f ((e x)⁻¹ * e y) = f (x⁻¹ * y)) (x y : G) :
    evolution f t (e x) (e y) = evolution f t x y := by
  let ρ := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  have hc : Continuous ρ := continuous_id.matrix_reindex e.symm e.symm
  have hρ : ρ (hamiltonian f) = hamiltonian f := by
    ext a b
    exact congrArg Complex.ofReal (h a b)
  have hx : ρ (evolution f t) = evolution f t := by
    rw [evolution, NormedSpace.map_exp ρ hc, map_smul, hρ]
  exact congrArg (fun M : Matrix G G ℂ => M x y) hx

theorem evolution_left (f : G → ℝ) (t : ℝ) (a x y : G) :
    evolution f t (a * x) (a * y) = evolution f t x y :=
  evolution_invariant f t (Equiv.mulLeft a) (by
    intro i j
    change f ((a * i)⁻¹ * (a * j)) = _
    congr 1
    group) x y

/-- Identity launch at time zero. -/
@[simp]
theorem amp_zero (f : G → ℝ) (g : G) :
    amp f 0 g = if g = 1 then 1 else 0 := by
  simp [amp, evolution, NormedSpace.exp_zero, Matrix.one_apply]

/-- For any launch, measure the displacement relative to the initial position. -/
theorem amp_from (f : G → ℝ) (t : ℝ) (a g : G) :
    evolution f t g a = amp f t (a⁻¹ * g) := by
  simpa only [amp, inv_mul_cancel] using (evolution_left f t a⁻¹ g a).symm

theorem evolution_right (f : G → ℝ) (hc : ∀ x y, f (x * y * x⁻¹) = f y)
    (t : ℝ) (a x y : G) :
    evolution f t (x * a) (y * a) = evolution f t x y :=
  evolution_invariant f t (Equiv.mulRight a) (by
    intro i j
    change f ((i * a)⁻¹ * (j * a)) = _
    rw [← hc a⁻¹ (i⁻¹ * j)]
    congr 1
    group) x y

theorem amp_central (f : G → ℝ) (hc : ∀ x y, f (x * y * x⁻¹) = f y)
    (t : ℝ) (x y : G) : amp f t (x * y * x⁻¹) = amp f t y := by
  unfold amp
  simpa only [mul_one, mul_inv_cancel] using
    (evolution_right f hc t x⁻¹ (x * y) (x * 1)).trans (evolution_left f t x y 1)

theorem amp_orthogonal (f : G → ℝ) (hc : ∀ x y, f (x * y * x⁻¹) = f y)
    (hsymm : ∀ x, f x⁻¹ = f x) (t : ℝ) (a b : G) :
    ∑ g : G, amp f t (a * g) * star (amp f t (b * g)) =
      if a = b then (1 : ℂ) else 0 := by
  have h : ∀ x g : G, amp f t (x * g) = evolution f t x g⁻¹ := by
    intro x g
    simpa only [amp, inv_mul_cancel] using evolution_right f hc t g x g⁻¹
  have m := congrArg (fun M : Matrix G G ℂ => M a b) (evolution_unitary f hsymm t)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at m
  simp_rw [h]
  exact (Equiv.sum_comp (Equiv.inv G) (fun g => evolution f t a g * star (evolution f t b g))).trans m

theorem amp_normalized (f : G → ℝ) (hsymm : ∀ x, f x⁻¹ = f x) (t : ℝ) :
    ∑ g : G, ‖amp f t g‖ ^ 2 = 1 := by
  have m := congrArg (fun M : Matrix G G ℂ => M 1 1) (evolution_unitary f hsymm t)
  have h : ∀ g : G, evolution f t 1 g = amp f t g⁻¹ := by
    intro g
    simpa only [amp, mul_one, inv_mul_cancel] using (evolution_left f t g⁻¹ 1 g).symm
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true,
    h, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at m
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  exact (Equiv.sum_comp (Equiv.inv G) (fun g => ((‖amp f t g‖ ^ 2 : ℝ) : ℂ))).symm.trans m

theorem amp_continuous (f : G → ℝ) (g : G) : Continuous fun t => amp f t g := by
  let : SeminormedRing (Matrix G G ℂ) := Matrix.linftyOpSemiNormedRing
  let : NormedRing (Matrix G G ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℚ (Matrix G G ℂ) := Matrix.linftyOpNormedAlgebra
  let : NormedAlgebra ℂ (Matrix G G ℂ) := Matrix.linftyOpNormedAlgebra
  have h : Continuous (evolution f) :=
    NormedSpace.exp_continuous.comp
      ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)
  exact h.matrix_elem g 1

/-- Cesàro average of the Born probability over a finite time interval. -/
def avgProb (f : G → ℝ) (T : ℝ) (g : G) : ℝ :=
  (∫ t in (0 : ℝ)..T, ‖amp f t g‖ ^ 2) / T

theorem average_event (f : G → ℝ) (s : Finset G) (T : ℝ) :
    ∑ g ∈ s, avgProb f T g =
      (∫ t in (0 : ℝ)..T, ∑ g ∈ s, ‖amp f t g‖ ^ 2) / T := by
  unfold avgProb
  rw [← Finset.sum_div, intervalIntegral.integral_finsetSum
    (f := fun g t => ‖amp f t g‖ ^ 2)
    (fun g _ => ((amp_continuous f g).norm.pow 2).intervalIntegrable _ _)]

theorem average_bound (f : G → ℝ) (s : Finset G) {B : ℝ}
    (h : ∀ t : ℝ, ∑ g ∈ s, ‖amp f t g‖ ^ 2 ≤ B) {T : ℝ} (hT : 0 < T) :
    ∑ g ∈ s, avgProb f T g ≤ B := by
  rw [average_event, div_le_iff₀ hT]
  have hcon : Continuous (fun t => ∑ g ∈ s, ‖amp f t g‖ ^ 2) :=
    continuous_finsetSum _ (fun g _ => (amp_continuous f g).norm.pow 2)
  have m := intervalIntegral.integral_mono_on (μ := volume) hT.le
    (hcon.intervalIntegrable _ _) (intervalIntegrable_const (c := B)) (fun t _ => h t)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm T] using m

theorem average_normalized (f : G → ℝ) (hsymm : ∀ x, f x⁻¹ = f x) {T : ℝ} (hT : 0 < T) :
    ∑ g : G, avgProb f T g = 1 := by
  simp_rw [average_event, amp_normalized f hsymm]
  simp [intervalIntegral.integral_const, hT.ne']

theorem average_nonneg (f : G → ℝ) {T : ℝ} (hT : 0 < T) (g : G) :
    0 ≤ avgProb f T g :=
  div_nonneg (intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _)) hT.le

/-- Each coordinate is a finite Fourier sum. There is no requirement that
the spectrum be simple or that the evolution be periodic. -/
theorem amp_finite (f : G → ℝ) (hsymm : ∀ x, f x⁻¹ = f x) (g : G) :
    ∃ (c : G → ℂ) (r : G → ℝ), ∀ t : ℝ,
      amp f t g = ∑ j : G, c j * Complex.exp ((r j : ℂ) * Complex.I * t) := by
  let h := hamiltonian_hermitian f hsymm
  let U : (Matrix G G ℂ)ˣ := Unitary.toUnits h.eigenvectorUnitary
  let D : G → ℂ := fun j => (h.eigenvalues j : ℂ)
  have hd : hamiltonian f = U.val * Matrix.diagonal D * U.inv := h.spectral_theorem
  refine ⟨fun j => U.val g j * U.inv j 1, h.eigenvalues, ?_⟩
  intro t
  let z : ℂ := (t : ℂ) * Complex.I
  have hu : evolution f t =
      U.val * Matrix.diagonal (NormedSpace.exp (z • D)) * U.inv := by
    unfold evolution
    rw [hd, ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
    change NormedSpace.exp
      ((↑U : Matrix G G ℂ) * Matrix.diagonal (z • D) * (↑(U⁻¹) : Matrix G G ℂ)) = _
    rw [Matrix.exp_units_conj, Matrix.exp_diagonal]
    rfl
  rw [amp, hu, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Pi.coe_exp, Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ]
  have harg : z * D j = (h.eigenvalues j : ℂ) * Complex.I * t := by
    unfold z D
    ring
  rw [harg]
  ring

theorem probability_finite (f : G → ℝ) (hsymm : ∀ x, f x⁻¹ = f x) (g : G) :
    ∃ (c : G × G → ℂ) (r : G × G → ℝ), ∀ t : ℝ,
      ((‖amp f t g‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : G × G, c j * Complex.exp ((r j : ℂ) * Complex.I * t) := by
  obtain ⟨c, r, h⟩ := amp_finite f hsymm g
  refine ⟨fun j => c j.1 * conj (c j.2), fun j => r j.1 - r j.2, ?_⟩
  intro t
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, h, map_sum,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_sub]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  ring

/- For nonzero frequency the integral has bounded numerator. At zero frequency
the average is constant. This keeps every cross term of repeated eigenvalues. -/
private theorem wave_average (r : ℝ) :
    ∃ L : ℂ, Tendsto
      (fun T : ℝ =>
        (∫ t in (0 : ℝ)..T, Complex.exp ((r : ℂ) * Complex.I * t)) / (T : ℂ))
      atTop (𝓝 L) := by
  let z := (r : ℂ) * Complex.I
  change ∃ L : ℂ, Tendsto
    (fun T : ℝ => (∫ t in (0 : ℝ)..T, Complex.exp (z * t)) / (T : ℂ)) atTop (𝓝 L)
  by_cases hz : z = 0
  · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp [hz, intervalIntegral.integral_const, Complex.real_smul, hT.ne']
  refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hlim : Tendsto (fun T : ℝ => (2 / ‖z‖) / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hnorm : ‖Complex.exp (z * T)‖ = 1 := by
    rw [show z * T = (↑(r*T) : ℂ) * Complex.I by unfold z; rw [Complex.ofReal_mul]; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [integral_exp_mul_complex hz, Complex.ofReal_zero, mul_zero, Complex.exp_zero, norm_div,
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  apply div_le_div_of_nonneg_right _ hT.le
  apply div_le_div_of_nonneg_right _ (norm_nonneg z)
  simpa only [hnorm, norm_one, one_add_one_eq_two] using
    norm_sub_le (Complex.exp (z * T)) 1

/-- The finite-time averages converge coordinatewise as the upper endpoint
tends to infinity. This definition is independent of an eigenbasis. -/
def limitProb (f : G → ℝ) (g : G) : ℝ :=
  limUnder atTop (fun T : ℝ => avgProb f T g)

/-- Existence of the limiting distribution for every finite real symmetric kernel. -/
theorem average_tendsto (f : G → ℝ) (hsymm : ∀ x, f x⁻¹ = f x) (g : G) :
    Tendsto (fun T : ℝ => avgProb f T g) atTop (𝓝 (limitProb f g)) := by
  obtain ⟨c, r, hrepr⟩ := probability_finite f hsymm g
  let w (j : G × G) (t : ℝ) := Complex.exp ((r j : ℂ) * Complex.I * t)
  choose L hL using fun j => wave_average (r j)
  let S : ℂ := ∑ j, c j * L j
  have hlim : Tendsto (fun T : ℝ => (avgProb f T g : ℂ)) atTop (𝓝 S) := by
    have hs : Tendsto (fun T : ℝ =>
        ∑ j, c j * ((∫ t in (0 : ℝ)..T, w j t) / (T : ℂ))) atTop (𝓝 S) :=
      tendsto_finsetSum _ fun j _ => (hL j).const_mul _
    refine hs.congr' (Eventually.of_forall fun T => ?_)
    dsimp only
    rw [avgProb, Complex.ofReal_div, ← intervalIntegral.integral_ofReal]
    simp_rw [hrepr]
    have hi : ∀ j ∈ Finset.univ, IntervalIntegrable (fun t => c j * w j t) volume 0 T := by
      intro j _
      apply Continuous.intervalIntegrable
      unfold w
      fun_prop
    rw [intervalIntegral.integral_finsetSum (f := fun j t => c j * w j t) hi,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_div_assoc]
  have hl : Tendsto (fun T : ℝ => avgProb f T g) atTop (𝓝 S.re) :=
    (Complex.continuous_re.tendsto S).comp hlim
  rwa [limitProb, hl.limUnder_eq]

theorem limiting_event (f : G → ℝ) (hsymm : ∀ x, f x⁻¹ = f x) (s : Finset G) :
    Tendsto (fun T : ℝ => ∑ g ∈ s, avgProb f T g) atTop
      (𝓝 (∑ g ∈ s, limitProb f g)) :=
  tendsto_finsetSum _ fun g _ => average_tendsto f hsymm g

theorem limiting_bound (f : G → ℝ) (hsymm : ∀ x, f x⁻¹ = f x) (s : Finset G) {B : ℝ}
    (h : ∀ t : ℝ, ∑ g ∈ s, ‖amp f t g‖ ^ 2 ≤ B) :
    ∑ g ∈ s, limitProb f g ≤ B :=
  le_of_tendsto (limiting_event f hsymm s)
    ((eventually_gt_atTop 0).mono fun _ hT => average_bound f s h hT)

theorem limiting_normalized (f : G → ℝ) (hsymm : ∀ x, f x⁻¹ = f x) :
    ∑ g, limitProb f g = 1 :=
  tendsto_nhds_unique (limiting_event f hsymm Finset.univ)
    (tendsto_const_nhds.congr'
      ((eventually_gt_atTop 0).mono fun _ hT => (average_normalized f hsymm hT).symm))

theorem limiting_nonneg (f : G → ℝ) (hsymm : ∀ x, f x⁻¹ = f x) (g : G) :
    0 ≤ limitProb f g :=
  ge_of_tendsto (average_tendsto f hsymm g)
    ((eventually_gt_atTop 0).mono fun _ hT => average_nonneg f hT g)

theorem average_lower (f : G → ℝ) (s : Finset G) {B : ℝ}
    (h : ∀ t : ℝ, B ≤ ∑ g ∈ s, ‖amp f t g‖ ^ 2) {T : ℝ} (hT : 0 < T) :
    B ≤ ∑ g ∈ s, avgProb f T g := by
  rw [average_event, le_div_iff₀ hT]
  have hcon : Continuous (fun t => ∑ g ∈ s, ‖amp f t g‖ ^ 2) :=
    continuous_finsetSum _ (fun g _ => (amp_continuous f g).norm.pow 2)
  have m := intervalIntegral.integral_mono_on (μ := volume) hT.le
    (intervalIntegrable_const (c := B)) (hcon.intervalIntegrable _ _) (fun t _ => h t)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm T] using m

theorem limiting_lower (f : G → ℝ) (hsymm : ∀ x, f x⁻¹ = f x) (s : Finset G) {B : ℝ}
    (h : ∀ t : ℝ, B ≤ ∑ g ∈ s, ‖amp f t g‖ ^ 2) :
    B ≤ ∑ g ∈ s, limitProb f g :=
  ge_of_tendsto (limiting_event f hsymm s)
    ((eventually_gt_atTop 0).mono fun _ hT => average_lower f s h hT)

end ShuffleWalk
