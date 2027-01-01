module

public import Distinctions.Core.FiniteProbInfo

@[expose] public section

/-!
# The crossing identity (Autonomy, pp. 4 and 8)

Pool visits at one live level. The number of visits is an expected count and
need not be integral. The incoming balance is the only dynamical premise of
`crossing`. The three outgoing identities follow from the actual gain event.
-/

noncomputable section
namespace Distinctions.Autonomy
open FiniteProbInfo

structure Visits (Ω : Type*) [Fintype Ω] where
  P : Law Ω
  n : ℝ
  pos : 0 < n
  A : Ω → ℝ
  C : Ω → ℝ
  action : ∀ i, A i = 1 ∨ A i = -1
  wiring : ∀ i, C i = 1 ∨ C i = -1

/-- With arguments U, u, u-b this gives Fᵢ. With the preceding downcrossings
and incoming imbalance it gives Hᵢ₋₁. -/
def energy (U u imbalance L : ℝ) : ℝ := U^2 - u^2 + L * imbalance^2

namespace Visits
variable {Ω : Type*} [Fintype Ω] (v : Visits Ω)

def gain (i : Ω) : ℝ := if v.A i = v.C i then 1 else 0
def loss (i : Ω) : ℝ := 1 - v.gain i

def U : ℝ := v.n * v.P.mean v.gain
def D : ℝ := v.n * v.P.mean v.loss
def u : ℝ := v.n * v.P.mean (fun i => v.gain i * v.C i)
def d : ℝ := v.n * v.P.mean (fun i => v.loss i * v.C i)

theorem visits : v.U + v.D = v.n := by
  unfold U D loss
  rw [v.P.mean_sub, v.P.mean_const]
  ring

theorem drift : v.U - v.D = v.n * v.P.mean (fun i => v.A i * v.C i) := by
  rw [U, D, ← mul_sub, ← v.P.mean_sub]
  apply congrArg (v.n * ·)
  apply v.P.mean_congr
  intro i
  rcases v.action i with ha | ha <;> rcases v.wiring i with hc | hc <;>
    norm_num [loss, gain, ha, hc]

theorem signed_sum : v.u + v.d = v.n * v.P.mean v.C := by
  rw [u, d, ← mul_add, ← v.P.mean_add]
  exact congrArg (v.n * ·) (v.P.mean_congr fun i => by unfold loss; ring)

theorem signed_diff : v.u - v.d = v.n * v.P.mean v.A := by
  rw [u, d, ← mul_sub, ← v.P.mean_sub]
  apply congrArg (v.n * ·)
  apply v.P.mean_congr
  intro i
  rcases v.action i with ha | ha <;> rcases v.wiring i with hc | hc <;>
    norm_num [loss, gain, ha, hc]

/-- For the paper take L = (1 − ℓm)⁻¹, b = m dᵢ inside and b = ℓ uᴮ at
the reflecting cap. The common square cancels for any coefficient L. -/
theorem crossing (ℓ prevUp b L : ℝ) (balance : v.u - b = ℓ * prevUp - v.d) :
    energy v.U v.u (v.u - b) L - energy v.D v.d (ℓ * prevUp - v.d) L =
      v.n^2 * v.P.cov v.A v.C := by
  calc
    _ = (v.U + v.D) * (v.U - v.D) - (v.u - v.d) * (v.u + v.d) := by
      rw [balance]
      unfold energy
      ring
    _ = _ := by
      rw [v.visits, v.drift, v.signed_diff, v.signed_sum, Law.cov]
      ring

theorem balance_iff (ℓ prevUp b L : ℝ) (balance : v.u - b = ℓ * prevUp - v.d) :
    energy v.U v.u (v.u - b) L = energy v.D v.d (ℓ * prevUp - v.d) L ↔
      v.P.cov v.A v.C = 0 := by
  rw [← sub_eq_zero, v.crossing ℓ prevUp b L balance, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 v.pos.ne')]

theorem constant_action (a : ℝ) (h : ∀ i, v.A i = a) : v.P.cov v.A v.C = 0 := by
  rw [Law.cov, (funext h : v.A = fun _ => a), v.P.mean_scale, v.P.mean_const, sub_self]

/-- Sign-specific odds control the energy ratio on a split level. -/
theorem split_bound (κ L x : ℝ) (hk : 1 ≤ κ) (hL : 0 ≤ L)
    (hp : v.U + v.u ≤ κ * (v.D - v.d)) (hm : v.U - v.u ≤ κ * (v.D + v.d)) :
    energy v.U v.u x L ≤ κ^2 * energy v.D v.d x L := by
  have nonneg (s : ℝ) (hs : s = 1 ∨ s = -1) : 0 ≤ v.U + s * v.u := by
    rw [U, u, mul_left_comm s, ← mul_add, ← v.P.mean_scale, ← v.P.mean_add]
    apply mul_nonneg v.pos.le
    apply v.P.mean_nonneg
    intro i
    rcases hs with h | h <;> rcases v.wiring i with hc | hc <;>
      unfold gain <;> split <;> norm_num [h, hc]
  have hu := nonneg (-1) (Or.inr rfl)
  have hv := nonneg 1 (Or.inl rfl)
  rw [neg_one_mul, ← sub_eq_add_neg] at hu
  rw [one_mul] at hv
  have hprod := mul_le_mul hp hm hu (hv.trans hp)
  have hx := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hk (n := 2))) (mul_nonneg hL (sq_nonneg x))
  unfold energy
  linarith only [hprod, hx]

end Visits

def correction (ℓ m u d : ℝ) : ℝ := (ℓ*u^2 - 2*u*d + m*d^2) / (1 - ℓ*m)

theorem interior_energy (ℓ m U u d : ℝ) (h : 1 - ℓ*m ≠ 0) :
    energy U u (u - m*d) (1 - ℓ*m)⁻¹ = U^2 + m * correction ℓ m u d ∧
    energy (U+1) d (ℓ*u - d) (1 - ℓ*m)⁻¹ = (U+1)^2 + ℓ * correction ℓ m u d := by
  unfold energy correction
  constructor <;> field_simp <;> ring

end Distinctions.Autonomy
