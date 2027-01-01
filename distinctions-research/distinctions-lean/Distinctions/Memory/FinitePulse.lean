module

public import Distinctions.Memory.Reciprocity
public import Distinctions.Probe.RemoteKernel

@[expose] public section

/-!
# A single finite pulse strength, What a Memory Must Do §§32–33

The conditional responses come from the ordered word law in §31. For
each sign of the pulse there is a unit tangent. Exact comparisons use
both orientations and both frame orders. All formulas include outcomes
of zero probability, for which no conditional word law is needed.
-/

noncomputable section
namespace Distinctions.Memory

open RealInnerProductSpace Matrix

variable {G W Y Ω : Type} [Group G] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype Ω]

/-- Joint response data from §30. The weighted average channel is
independent of the distant setting. -/
structure Carrier (G W Y Ω : Type) [Group G] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [Fintype Ω] where
  p : Y → Ω → ℝ
  D : Y → Ω → G → W →ₗ[ℝ] W
  nonneg : ∀ y b, 0 ≤ p y b
  normalized : ∀ y, ∑ b, p y b = 1
  average : ∀ y z a w, (∑ b, p y b • D y b a w) = ∑ b, p z b • D z b a w
  words : ∀ y b, 0 < p y b → WordLaw (p y b) (D y b)

namespace Carrier

variable (P : Carrier G W Y Ω)

/-- One orientation, including its outcome probability. -/
def entry (u : W) (y : Y) (b : Ω) (g h : G) :=
  P.p y b * ⟪u, P.D y b (g⁻¹ * h) u⟫

theorem symmetric (u : W) (y : Y) (b : Ω) (g h : G) :
    P.entry u y b g h = P.entry u y b h g := by
  rcases (P.nonneg y b).eq_or_lt with hz | hp
  · simp [entry, ← hz]
  · rw [entry, entry, (P.words y b hp).reciprocal]

theorem diagonal {u : W} (hu : ‖u‖ = 1) (y : Y) (b : Ω) (g : G) :
    P.entry u y b g g = P.p y b := by
  rcases (P.nonneg y b).eq_or_lt with hz | hp
  · simp [entry, ← hz]
  · simp [entry, (P.words y b hp).unit, real_inner_self_eq_norm_sq, hu]

theorem common (u : W) (y z : Y) (g h : G) :
    ∑ b, P.entry u y b g h = ∑ b, P.entry u z b g h := by
  have he := congrArg (fun x : W => ⟪u,x⟫) (P.average y z (g⁻¹ * h) u)
  simpa only [inner_sum, real_inner_smul_right] using he

theorem scalar_positive {n : ℕ} (u : W) (y : Y) (b : Ω) (g : Fin n → G) (a : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * (P.entry u y b (g i) (g j) * a j) := by
  rcases (P.nonneg y b).eq_or_lt with hz | hp
  · simp [entry, ← hz]
  have hh := mul_nonneg hp.le ((P.words y b hp).positive g (fun i => a i • u))
  refine hh.trans_eq ?_
  simp only [entry, map_smul, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The two orientations may have different tangent directions. -/
def kernel (u v : W) (y : Y) (b : Ω) (g h : G) :=
  (P.entry u y b g h + P.entry v y b g h) / 2

theorem kernel_symmetric (u v : W) (y : Y) (b : Ω) (g h : G) :
    P.kernel u v y b g h = P.kernel u v y b h g := by
  rw [kernel, kernel, P.symmetric u, P.symmetric v]

theorem kernel_diagonal {u v : W} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (y : Y) (b : Ω) (g : G) : P.kernel u v y b g g = P.p y b := by
  rw [kernel, P.diagonal hu, P.diagonal hv]
  ring

theorem kernel_invariant (u v : W) (y : Y) (b : Ω) (a g h : G) :
    P.kernel u v y b (a * g) (a * h) = P.kernel u v y b g h := by
  simp [kernel, entry, mul_assoc]

theorem kernel_psd {n : ℕ} (u v : W) (y : Y) (b : Ω) (g : Fin n → G) :
    (Matrix.of fun i j => P.kernel u v y b (g i) (g j)).PosSemidef := by
  constructor
  · ext i j
    simpa using P.kernel_symmetric u v y b (g j) (g i)
  intro a
  have h := div_nonneg (add_nonneg (P.scalar_positive u y b g a)
    (P.scalar_positive v y b g a)) (by norm_num : (0 : ℝ) ≤ 2)
  refine h.trans_eq ?_
  simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, of_apply, kernel,
    div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Embed the finite-strength experiment into the positive-kernel model
of One Local Probe, with all outcomes and every remote setting. -/
def kernels {u v : W} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : Probe.ProbeKernels G Y Ω where
  K := P.kernel u v
  positive y b _ g := P.kernel_psd u v y b g
  diagonal y b g h := by rw [P.kernel_diagonal hu hv, P.kernel_diagonal hu hv]
  normalized y g := by simp only [P.kernel_diagonal hu hv, P.normalized]
  common y z g h := by
    simp only [kernel, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
      P.common u y z, P.common v y z]

end Carrier
end Distinctions.Memory
