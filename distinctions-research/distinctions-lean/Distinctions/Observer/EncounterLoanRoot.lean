module

public import Distinctions.Observer.EncounterLoanPulse
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Taking a quarter of a pulse without choosing a basis

If an invertible matrix and its inverse sum to c times identity,
normalizing identity plus the matrix gives a square root. The same
conjugation reversing the original pulse reverses both nested roots.
-/

noncomputable section
namespace Distinctions.Observer.EncounterLoan

variable {M : Type*} [Ring M] [Algebra ℝ M]

structure Angle (v : Mˣ) (c : ℝ) : Prop where
  center : (v : M) + (↑v⁻¹ : M) = c • (1 : M)
  pos : 0 ≤ c

variable {v r : Mˣ} {c : ℝ}

theorem Angle.back (h : Angle v c) : Angle v⁻¹ c := by
  exact ⟨by simpa [add_comm] using h.center,h.pos⟩

def root (v : Mˣ) (c : ℝ) : M := (Real.sqrt (2+c))⁻¹ • (1+(v : M))

theorem sum_root (h : Angle v c) : root v c + root v⁻¹ c = Real.sqrt (2+c) • (1 : M) := by
  have hp : 0 < 2+c := by linarith [h.pos]
  have eq : (Real.sqrt (2+c))⁻¹ * (2+c) = Real.sqrt (2+c) := by
    calc
      _ = (Real.sqrt (2+c))⁻¹ * (Real.sqrt (2+c))^2 :=
        congrArg _ (Real.sq_sqrt hp.le).symm
      _ = _ := by rw [sq,← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr hp).ne',one_mul]
  rw [root,root,← smul_add,add_add_add_comm,h.center,← two_smul ℝ (1:M),
      ← add_smul,smul_smul,eq]

theorem inv_root (h : Angle v c) : root v c * root v⁻¹ c = 1 := by
  calc
    _ = (Real.sqrt (2+c))⁻¹ • (root v c * (1 + (↑v⁻¹ : M))) := by
      rw [root,root,mul_smul_comm]
    _ = (Real.sqrt (2+c))⁻¹ • (root v c + root v⁻¹ c) := by
      rw [mul_add,mul_one,root,smul_mul_assoc,add_mul,one_mul,Units.mul_inv]
      rw [add_comm (↑v⁻¹ : M)]
      rfl
    _ = 1 := by
      rw [sum_root h,smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.mpr (by linarith [h.pos])).ne',
        one_smul]

def half (h : Angle v c) : Mˣ :=
  ⟨root v c,root v⁻¹ c,inv_root h,by simpa using inv_root h.back⟩

theorem half_angle (h : Angle v c) : Angle (half h) (Real.sqrt (2+c)) :=
  ⟨sum_root h,Real.sqrt_nonneg _⟩

theorem square (h : Angle v c) : (half h)^2 = v := by
  have he : (half h)⁻¹ * v = half h := by
    apply Units.ext
    change root v⁻¹ c * (v : M) = root v c
    rw [root,root,smul_mul_assoc,add_mul,Units.inv_mul,one_mul,add_comm (v:M)]
  rw [sq]
  exact (inv_mul_eq_iff_eq_mul.mp he).symm

theorem quarter (h : Angle v c) : (half (half_angle h))^4 = v := by
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,square,square]

theorem reverse_half (h : Angle v c) (hr : r*v = v⁻¹*r) :
    r * half h = (half h)⁻¹ * r := by
  have he : (r : M) * (v : M) = (↑v⁻¹ : M) * (r : M) := congrArg Units.val hr
  apply Units.ext
  change (r : M) * root v c = root v⁻¹ c * (r : M)
  rw [root,root,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul,he]

def commutator (x z : Mˣ) (hx : Angle x 0) (hz : Angle z 0) (a b q : Bool) : Mˣ :=
  loop (block z (half hz) (half (half_angle hx)) a b) (if q then z else 1)

theorem loan (x z : Mˣ) (hx : Angle x 0) (hz : Angle z 0)
    (anti : x*z = -(z*x)) (a b q : Bool) :
    commutator x z hx hz a b q = if q && !(a || b) then -1 else 1 := by
  have he : x⁻¹ = -x := by
    have h := hx.center
    rw [zero_smul] at h
    exact Units.ext (eq_neg_of_add_eq_zero_right h)
  have hr : z*x = x⁻¹*z := by rw [he,neg_mul,anti,neg_neg]
  apply sign _ _ _ _ _ (reverse_half _ (reverse_half _ hr))
  rw [quarter,anti,neg_one_mul]

end Distinctions.Observer.EncounterLoan
