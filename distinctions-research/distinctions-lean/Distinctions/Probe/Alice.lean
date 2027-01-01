module

public import Distinctions.Comparison.Representation

@[expose] public section

/-!
# Binary tests in the cyclic representation

The symmetric part of each shift determines a binary effect. Its two
quadratic forms are squared lengths of differences and sums of shifts.
The joint probability against an operator in the commutant only needs
two entries of that operator's kernel. These identities also hold before
normalizing the cyclic vector.
-/

noncomputable section
namespace Distinctions.Probe.Alice

open Distinctions.Comparison Distinctions.Comparison.Cyclic

variable {G : Type} [Group G] {f : G → ℝ}

/-- The yes effect associated with control `a`. -/
def A (f : G → ℝ) (a : G) : space f →ₗ[ℝ] space f :=
  (1/4 : ℝ) • ((2 : ℝ) • LinearMap.id - act f a - act f a⁻¹)

theorem shift_adjoint (h : PositiveKernel f) (a : G) (x y : space f) :
    row h (act f a x) y = row h x (act f a⁻¹ y) := by
  rw [← invariant h a x (act f a⁻¹ y), ← act_mul, mul_inv_cancel, act_one]

theorem row_A (h : PositiveKernel f) (a : G) (x y : space f) :
    row h x (A f a y) =
      (2 * row h x y - row h x (act f a y) - row h (act f a x) y) / 4 := by
  simp only [A, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_sub, smul_eq_mul, shift_adjoint h a]
  ring

theorem selfAdjoint (h : PositiveKernel f) (a : G) (x y : space f) :
    row h (A f a x) y = row h x (A f a y) := by
  rw [symmetric h (A f a x), row_A, row_A, symmetric h y x,
    symmetric h y (act f a x), symmetric h (act f a y) x]
  ring

/-- Each outcome factors as a sum or difference of shifts paired against itself. -/
theorem squares (h : PositiveKernel f) (a : G) (x y : space f) :
    row h (x - act f a x) (y - act f a y) = 4 * row h x (A f a y) ∧
    row h (x + act f a x) (y + act f a y) = 4 * (row h x y - row h x (A f a y)) := by
  rw [row_A]
  constructor
  · rw [symmetric h (x - act f a x), map_sub, symmetric h (y - act f a y) x,
      symmetric h (y - act f a y) (act f a x), map_sub, map_sub, invariant]
    ring
  · rw [symmetric h (x + act f a x), map_add, symmetric h (y + act f a y) x,
      symmetric h (y + act f a y) (act f a x), map_add, map_add, invariant]
    ring

/-- The two joint outcomes split the weight of any positive operator
commuting with the given shift. No relation between remote settings is needed. -/
theorem joint_bounds (h : PositiveKernel f) (a : G) (B : space f →ₗ[ℝ] space f)
    (hc : ∀ x, act f a (B x) = B (act f a x))
    (hp : ∀ x, 0 ≤ row h x (B x)) (x : space f) :
    0 ≤ row h x (A f a (B x)) ∧ row h x (A f a (B x)) ≤ row h x (B x) := by
  have hm := hp (x - act f a x)
  have hs := hp (x + act f a x)
  rw [map_sub, ← hc, (squares h a x (B x)).1] at hm
  rw [map_add, ← hc, (squares h a x (B x)).2] at hs
  constructor <;> linarith

theorem bounds (h : PositiveKernel f) (a : G) (x : space f) :
    0 ≤ row h x (A f a x) ∧ row h x (A f a x) ≤ row h x x :=
  joint_bounds h a LinearMap.id (fun _ => rfl) (Cyclic.nonneg h) x

theorem commute (a : G) (B : space f →ₗ[ℝ] space f)
    (hc : ∀ g x, act f g (B x) = B (act f g x)) (x : space f) :
    A f a (B x) = B (A f a x) := by
  simp only [A, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_sub, hc]

/-- The joint yes probability when `B` is a remote effect and `f 1 = 1`. -/
theorem joint (h : PositiveKernel f) (a : G) (B : space f →ₗ[ℝ] space f)
    (k : G → G → ℝ)
    (hs : ∀ x y, row h (B x) y = row h x (B y))
    (hc : ∀ g x, act f g (B x) = B (act f g x))
    (hk : ∀ i j, eval f i (B (v f j)) = k i j) :
    row h (v f 1) (A f a (B (v f 1))) = (k 1 1 - k 1 a) / 2 := by
  have he (j : G) : row h (v f 1) (B (v f j)) = k 1 j := by
    rw [symmetric, row_v, hk]
  rw [row_A, hc, act_v, mul_one, ← hs (v f a), symmetric h (B (v f a)), he, he]
  ring

/-- Marginal probability for a normalized cyclic vector. -/
theorem marginal (h : PositiveKernel f) (h₁ : f 1 = 1) (a : G) :
    row h (v f 1) (A f a (v f 1)) = (1 - f a) / 2 := by
  simpa only [LinearMap.id_apply, inv_one, one_mul, h₁] using
    joint h a LinearMap.id (fun i j => f (i⁻¹ * j))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end Distinctions.Probe.Alice
