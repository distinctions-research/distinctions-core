module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Survival and return, Proposition 2

Differentiate entry by entry, keeping all matrix products in order. Cyclic
invariance of the trace is the only symmetry needed to count the marked
positions. All statements are finite and require no spectral gap.
-/
noncomputable section
namespace Distinctions.Return
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ordered insertion sum, before taking a trace. -/
def variation (T B : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 0
  | m+1 => variation T B m * T + T^m * B

theorem variation_trace (T B : Matrix ι ι ℝ) (m k : ℕ) :
    trace (variation T B m * T^k) = (m:ℝ) * trace (B * T^(m+k-1)) := by
  induction m generalizing k with
  | zero => simp [variation]
  | succ m ih =>
    rw [variation,add_mul,trace_add,mul_assoc,← pow_succ',ih,mul_assoc (T^m),
      trace_mul_comm (T^m),mul_assoc B,← pow_add,Nat.cast_succ,
      show m+(k+1)-1=m+k by omega,show m+1+k-1=m+k by omega,Nat.add_comm k m]
    ring

theorem entries_pow {T : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (hd : ∀ i j, HasDerivAt (fun t => T t i j) (B i j) 0) (m : ℕ) (i j : ι) :
    HasDerivAt (fun t => (T t ^ m) i j) (variation (T 0) B m i j) 0 := by
  induction m generalizing i j with
  | zero => simpa only [pow_zero,variation,Matrix.zero_apply] using
      hasDerivAt_const (0:ℝ) ((1 : Matrix ι ι ℝ) i j)
  | succ m ih =>
    simp only [pow_succ,variation,Matrix.add_apply,Matrix.mul_apply]
    rw [← sum_add_distrib]
    exact HasDerivAt.sum fun k _ => (ih i k).mul (hd k j)

theorem trace_power_deriv {T : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (hd : ∀ i j, HasDerivAt (fun t => T t i j) (B i j) 0) (m : ℕ) :
    HasDerivAt (fun t => trace (T t ^ m)) ((m:ℝ) * trace (B * T 0 ^ (m-1))) 0 := by
  have h := variation_trace (T 0) B m 0
  rw [pow_zero,mul_one,add_zero] at h
  rw [← h]
  exact HasDerivAt.sum (u:=univ) (A:=fun i t => (T t ^ m) i i)
    (A':=fun i => variation (T 0) B m i i) fun i _ => entries_pow hd m i i

def coefficient (T B : Matrix ι ι ℝ) (m : ℕ) :=
  trace (B * T^(m-1)) / trace (T^m)

def survival (T : ℝ → Matrix ι ι ℝ) (m : ℕ) (t : ℝ) :=
  trace (T t ^ m) / trace (T 0 ^ m)

/-- The per-cut price can encode the result of any independent comparison.
The normalization is conditional on circuit length. -/
theorem survival_deriv {T : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} (charge : ℝ)
    (hd : ∀ i j, HasDerivAt (fun t => T t i j) (-charge * B i j) 0)
    (m : ℕ) (hp : 0 < trace (T 0 ^ m)) :
    survival T m 0 = 1 ∧ HasDerivAt (fun t => -Real.log (survival T m t))
      ((m:ℝ) * coefficient (T 0) B m * charge) 0 := by
  have h₀ : survival T m 0 = 1 := div_self hp.ne'
  have h := trace_power_deriv (T:=T) (B:=(-charge) • B) hd m
  have ha := h.div_const (trace (T 0 ^ m))
  have hl := (ha.log (div_self hp.ne' ▸ one_ne_zero)).neg
  refine ⟨h₀,?_⟩
  rw [div_self hp.ne',div_one,Matrix.smul_mul,trace_smul,smul_eq_mul] at hl
  convert hl using 1
  unfold coefficient
  ring

theorem constant_coefficient (T : Matrix ι ι ℝ) (c : ℝ) {m : ℕ} (hm : 0 < m)
    (hp : 0 < trace (T ^ m)) : coefficient T (c • T) m = c := by
  rw [coefficient,Matrix.smul_mul,← pow_succ',Nat.sub_add_cancel hm,trace_smul,smul_eq_mul,
    mul_div_cancel_right₀ _ hp.ne']

end Distinctions.Return
