module

public import Distinctions.Probe.RemoteKernel
public import Distinctions.Core.FiniteMatrixQuantum

@[expose] public section

/-!
# Mixed states, unsharp local readouts and arbitrary joint remote effects

The signs at Alice can be Hermitian contractions. The unused diagonal
mass makes up the difference between their second moments and those of
reflections. Each remote effect commutes with Alice. There is no
commutation requirement among the remote effects themselves.
-/

noncomputable section
namespace Distinctions.Probe

open Matrix FiniteMatrixQuantum
open scoped ComplexOrder

variable {ι Y Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- In the eigenbasis of F, a commuting matrix has zero entries between
distinct eigenvalues. The same is then true for the square root. -/
theorem commute_sqrt {F A : Op ι} (hf : F.PosSemidef) (hc : Commute A F) :
    Commute A hf.sqrt := by
  let U : Op ι := hf.1.eigenvectorUnitary
  let d := hf.1.eigenvalues
  let D : Op ι := diagonal fun i => (d i : ℂ)
  let R : Op ι := diagonal fun i => (Real.sqrt (d i) : ℂ)
  let X := Uᴴ * A * U
  have hur : U * Uᴴ = 1 := hf.1.eigenvectorUnitary.2.2
  have hd : Uᴴ * F * U = D := hf.1.star_mul_self_mul_eq_diagonal
  have hx : X * D = D * X := by
    unfold X
    rw [← hd]
    calc
      _ = Uᴴ * A * (U * Uᴴ) * F * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * F * (U * Uᴴ) * A * U := by
        rw [hur, mul_one, mul_one, Matrix.mul_assoc Uᴴ A F, hc.eq, ← Matrix.mul_assoc Uᴴ F A]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hr : X * R = R * X := by
    ext i j
    have hij := congrFun (congrFun hx i) j
    unfold D at hij
    rw [mul_diagonal, diagonal_mul, mul_comm (↑(d i) : ℂ), mul_eq_mul_left_iff,
      Complex.ofReal_inj] at hij
    unfold R
    rw [mul_diagonal, diagonal_mul]
    rcases hij with he | he
    · rw [he, mul_comm]
    · rw [he, zero_mul, mul_zero]
  change A * (U * R * Uᴴ) = (U * R * Uᴴ) * A
  calc
    _ = U * (X * R) * Uᴴ := by
      unfold X
      simp only [← Matrix.mul_assoc, hur, one_mul]
    _ = U * (R * X) * Uᴴ := by rw [hr]
    _ = _ := by
      unfold X
      simp only [Matrix.mul_assoc, hur, mul_one]

theorem commuting_positive {A F : Op ι} (ha : A.PosSemidef) (hf : F.PosSemidef)
    (hc : Commute A F) : (A * F).PosSemidef := by
  have h := ha.conjTranspose_mul_mul_same hf.sqrt
  rwa [hf.posSemidef_sqrt.isHermitian.eq, ← (commute_sqrt hf hc).eq, Matrix.mul_assoc,
    hf.sqrt_mul_self] at h


/-- The subensemble second moment of a binary sign is at most its
weight. This works even when the effect has zero probability. -/
theorem effect_second_moment {ρ A F : Op ι} (hs : Density ρ) (ha : Binary A)
    (hf : F.PosSemidef) (hc : Commute A F) : mean ρ (A * A * F) ≤ mean ρ F := by
  have hp := commuting_positive ha.plus hf ((Commute.one_left F).add_left hc)
  have hm := commuting_positive ha.minus hf ((Commute.one_left F).sub_left hc)
  have hp' : 0 ≤ mean ρ ((1 - A) * (1 + A) * (1 - A) * F) := by
    have h := hs.nonneg (hp.conjTranspose_mul_mul_same (1 - A))
    rwa [ha.minus.isHermitian.eq, ← Matrix.mul_assoc, Matrix.mul_assoc _ F,
      ← ((Commute.one_left F).sub_left hc).eq, ← Matrix.mul_assoc] at h
  have hm' : 0 ≤ mean ρ ((1 + A) * (1 - A) * (1 + A) * F) := by
    have h := hs.nonneg (hm.conjTranspose_mul_mul_same (1 + A))
    rwa [ha.plus.isHermitian.eq, ← Matrix.mul_assoc, Matrix.mul_assoc _ F,
      ← ((Commute.one_left F).add_left hc).eq, ← Matrix.mul_assoc] at h
  simp only [sub_mul, add_mul, mul_add, mul_sub, one_mul, mul_one, mean_add, mean_sub] at hp' hm'
  linarith only [hp', hm']

def symmetricMoment (ρ A B F : Op ι) := (mean ρ (A * B * F) + mean ρ (B * A * F)) / 2

theorem effect_positive {ρ A B F : Op ι} (hs : Density ρ) (ha : Binary A) (hb : Binary B)
    (hf : F.PosSemidef) (hc : Commute A F) (hd : Commute B F) (t u v : ℝ) :
    0 ≤ markerForm (mean ρ F) (mean ρ (A * F)) (mean ρ (B * F)) (symmetricMoment ρ A B F)
      t u v := by
  let X := t • (1 : Op ι) - u • A - v • B
  have hh : X.IsHermitian := by
    simp [X, IsHermitian, ha.hermitian.eq, hb.hermitian.eq]
  have hx : Commute X F :=
    (((Commute.one_left F).smul_left t).sub_left (hc.smul_left u)).sub_left (hd.smul_left v)
  have h := hs.nonneg (hf.conjTranspose_mul_mul_same X)
  rw [hh.eq, Matrix.mul_assoc, ← hx.eq, ← Matrix.mul_assoc] at h
  simp only [X, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mean_sub,
    mean_smul] at h
  unfold markerForm symmetricMoment
  linear_combination h + (u ^ 2) * effect_second_moment hs ha hf hc +
    (v ^ 2) * effect_second_moment hs hb hf hd


/-- A mixed preparation, two arbitrary Alice binary measurements and a
joint POVM for each remote setting. These are the only commutation inputs. -/
structure MatrixSource (ι Y Ω : Type) [Fintype ι] [DecidableEq ι] [Fintype Ω] where
  state : Op ι
  alice : Fin 2 → Op ι
  effect : Y → Ω → Op ι
  density : Density state
  binary : ∀ x, Binary (alice x)
  positive : ∀ y w, (effect y w).PosSemidef
  complete : ∀ y, ∑ w, effect y w = 1
  commute : ∀ x y w, Commute (alice x) (effect y w)

namespace MatrixSource

variable (P : MatrixSource ι Y Ω)

theorem expectation_sum (H : Op ι) (y : Y) :
    ∑ w, mean P.state (H * P.effect y w) = mean P.state H := by
  simp only [mean, ← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, P.complete, mul_one]

theorem symmetric_sum (y : Y) :
    ∑ w, symmetricMoment P.state (P.alice 0) (P.alice 1) (P.effect y w) =
      (mean P.state (P.alice 0 * P.alice 1) + mean P.state (P.alice 1 * P.alice 0)) / 2 := by
  simp only [symmetricMoment, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
    P.expectation_sum]

def family : RemoteFamily Y Ω where
  data y := {
    mass w := mean P.state (P.effect y w)
    m x w := mean P.state (P.alice x * P.effect y w)
    k w := symmetricMoment P.state (P.alice 0) (P.alice 1) (P.effect y w)
    normalized := by simpa [P.density.mean_one] using P.expectation_sum 1 y
    positive w := effect_positive P.density (P.binary 0) (P.binary 1)
      (P.positive y w) (P.commute 0 y w) (P.commute 1 y w) }
  common y z := (P.symmetric_sum y).trans (P.symmetric_sum z).symm

/-- The ordinary joint probabilities agree with the Born expressions
using effects (I ± A)/2. -/
theorem born (x : Fin 2) (y : Y) (w : Ω) :
    (P.family.data y).plus x w = mean P.state
      (((1/2 : ℝ) • (1 + P.alice x)) * P.effect y w) ∧
    (P.family.data y).minus x w = mean P.state
      (((1/2 : ℝ) • (1 - P.alice x)) * P.effect y w) := by
  simp only [Remote.plus, Remote.minus, family, smul_mul_assoc, mean_smul, add_mul, sub_mul,
    one_mul, mean_add, mean_sub]
  constructor <;> ring

/-- Even just two crossed joint POVMs suffice. The pair data need not
have preassigned operators for Bob or Charlie. -/
theorem matrix_monogamy (Q : MatrixSource ι (Fin 2) Ω)
    {b₀ b₁ c₀ c₁ : Ω → ℝ} (hb₀ : Signed b₀) (hb₁ : Signed b₁)
    (hc₀ : Signed c₀) (hc₁ : Signed c₁) :
    (Q.family.data 0).score (Q.family.data 1) b₀ b₁ ^ 2 +
    (Q.family.data 1).score (Q.family.data 0) c₀ c₁ ^ 2 ≤ 8 :=
  (Q.family.data 0).crossed_monogamy _ (Q.family.common 0 1) hb₀ hb₁ hc₀ hc₁

end MatrixSource

end Distinctions.Probe
