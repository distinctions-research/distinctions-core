module

public import Spacetime.WorkerControls

/-!
# The exact price of two protected attempts

The success rate is sampled at just one configuration. The joint commutant
then fixes the entire effect. A credit is an upper bound on the allowed
outside payment in the operator inequality. On failure the calibrated
incoming floor must still be met.

The converse chooses the two output Hamiltonians freely subject to their
floors. It certifies a sharp boundary test. A specified physical converter
could have additional constraints.
-/

@[expose] public section
noncomputable section
namespace Workers.Price
open Matrix Retry
open scoped ComplexOrder MatrixOrder

variable {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
  {S : Matrix κ Site ℂ} {F : Matrix τ Site ℂ}
  {a b : ℤ} {d e p q u v : ℝ}

structure Attempt (S : Matrix κ Site ℂ) (F : Matrix τ Site ℂ)
    (a b : ℤ) (d e p u : ℝ) : Prop where
  iso : Sᴴ * S + Fᴴ * F = 1
  stationary : Sᴴ * S * H a b = H a b * (Sᴴ * S)
  safe : Protect F bit
  sample : (Sᴴ * S) 0 0 = (p : ℂ)
  account : Account S F (H a b + d • (1 : Sq)) e (bottom a b + d) u

theorem effect (joint : ScalarJoint (H a b) bit) (x : Attempt S F a b d e p u) :
    Sᴴ * S = p • (1 : Sq) := by
  obtain ⟨z,h⟩ := joint _ x.stationary (keeps_effect x.iso selfAdjoint x.safe)
  have t := x.sample
  rw [h, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at t
  rw [h,t,Complex.coe_smul]

theorem cost (joint : ScalarJoint (H a b) bit) (x : Attempt S F a b d e p u) :
    p * (e - (bottom a b + d)) ≤ u := by
  have he := effect joint x
  have hf : Fᴴ * F = (1-p) • (1 : Sq) := by
    rw [sub_smul, one_smul, ← he]
    exact eq_sub_of_add_eq' x.iso
  have t := service_floor x.account
  rw [he, hf, smul_smul, smul_smul, ← add_smul, add_assoc, ← add_smul] at t
  have low := lower_bound (a := a) (b := b) (r := e*p + (bottom a b + d)*(1-p) - (d+u))
    (by rw [sub_smul]; exact sub_le_iff_le_add.mpr t)
  linarith

def route (p : ℝ) : Sq := Real.sqrt p • (1 : Sq)

theorem probability (hp : 0 ≤ p) : (route p)ᴴ * route p = p • (1 : Sq) := by
  rw [route, conjTranspose_smul, star_trivial, conjTranspose_one, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, Real.mul_self_sqrt hp]

theorem attain (hp : 0 ≤ p) (hp' : p ≤ 1) (h : p * (e - (bottom a b + d)) ≤ u) :
    Attempt (route p) (route (1-p)) a b d e p u := by
  have hf := probability (sub_nonneg.mpr hp')
  constructor
  · rw [probability hp, hf, ← add_smul, add_sub_cancel, one_smul]
  · rw [probability hp, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  · apply of_readout selfAdjoint
    · rw [route, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, idempotent]
    · rw [route, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_sub,
        Matrix.mul_one, idempotent, sub_self, smul_zero]
  · rw [probability hp, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one]
  · refine ⟨e • (1 : Sq), (bottom a b + d) • (1 : Sq), le_rfl, le_rfl, ?_⟩
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, probability hp, hf, smul_smul, smul_smul,
      ← add_smul, add_assoc, ← add_smul, ← sub_le_iff_le_add, ← sub_smul, greatest]
    linarith

/-- Necessity holds with arbitrary finite output spaces and separate credits. -/
theorem two_costs {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {T : Matrix U Site ℂ} {G : Matrix V Site ℂ}
    {c : ℝ} {f g : ℤ → ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (x : Attempt S F 1 3 (c + f 1 + g 3) (adjusted c f g 1 1) p u)
    (y : Attempt T G 3 1 (c + f 3 + g 1) (adjusted c f g 3 3) q v) :
    p*q*mixed ≤ q*u + p*v := by
  have one := mul_le_mul_of_nonneg_left (cost joint13 x) hq
  have two := mul_le_mul_of_nonneg_left (cost joint31 y) hp
  unfold adjusted at one two
  unfold mixed
  linarith

/-- The same two single-site calibrations apply to both attempts. -/
def Both (p q u v : ℝ) : Prop :=
  ∃ (c : ℝ) (f g : ℤ → ℝ) (S F T G : Sq),
    Attempt S F 1 3 (c + f 1 + g 3) (adjusted c f g 1 1) p u ∧
    Attempt T G 3 1 (c + f 3 + g 1) (adjusted c f g 3 3) q v

theorem both_iff (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1) :
    Both p q u v ↔ p*q*mixed ≤ q*u + p*v := by
  constructor
  · rintro ⟨c,f,g,S,F,T,G,x,y⟩
    exact two_costs hp.le hq.le x y
  · intro h
    let g := fun i : ℤ => if i = 1 then u/p - bottom 1 1 + bottom 1 3 else 0
    refine ⟨0, fun _ => 0, g, route p, route (1-p), route q, route (1-q),
      attain hp.le hp' ?_, attain hq.le hq' ?_⟩
    · norm_num [adjusted,g]
      field_simp
      linarith
    · norm_num [adjusted,g]
      unfold mixed at h
      field_simp
      linarith

/-- The least common payment for the two nonzero rates. -/
theorem common_iff (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1) :
    Both p q u u ↔ p*q*mixed / (p+q) ≤ u := by
  rw [both_iff hp hp' hq hq', div_le_iff₀ (add_pos hp hq)]
  ring_nf

theorem equal_iff (hp : 0 < p) (hp' : p ≤ 1) :
    Both p p u u ↔ p*mixed / 2 ≤ u := by
  rw [common_iff hp hp' hp hp']
  have h : p*p*mixed / (p+p) = p*mixed / 2 := by
    field_simp
    ring
  rw [h]

/-- Requiring only a lower bound on both success rates has the same price. -/
theorem threshold_iff {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (∃ p q, r ≤ p ∧ p ≤ 1 ∧ r ≤ q ∧ q ≤ 1 ∧ Both p q u u) ↔ r*mixed / 2 ≤ u := by
  constructor
  · rintro ⟨p,q,hp,hp',hq,hq',x⟩
    have pos := add_pos (hr.trans_le hp) (hr.trans_le hq)
    have bound := (common_iff (hr.trans_le hp) hp' (hr.trans_le hq) hq').mp x
    refine le_trans ((le_div_iff₀ pos).mpr ?_) bound
    have a := sub_nonneg.mpr hp
    have b := sub_nonneg.mpr hq
    have m : 0 ≤ mixed := le_trans (by norm_num) mixed_bounds.1
    have h : r * (p + q) ≤ 2 * (p*q) := by
      linarith [mul_nonneg a (hr.le.trans hq), mul_nonneg b (hr.le.trans hp)]
    linarith [mul_le_mul_of_nonneg_right h m]
  · intro low
    exact ⟨r,r,le_rfl,hr',le_rfl,hr',(equal_iff hr hr').mpr low⟩

end Workers.Price
