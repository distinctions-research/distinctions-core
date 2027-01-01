module

public import Distinctions.Capacity.Integrability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed reciprocal response and reconstruction of capacity

The Laws of Forgetting §24 and Gravity Branch Note §1. In the **scalar**
basis the forward to reverse ratio equals the target to source capacity
ratio. Logs are evaluated on active edges only after checking positivity
of the ratio. Symmetry of the support follows from that check.
-/
noncomputable section
namespace Distinctions.Capacity
open Real Relation

variable {ι : Type*} {T : ι → ι → ℝ} {μ ν : ι → ℝ}

def Positive (μ : ι → ℝ) : Prop := ∀ i, 0 < μ i

def Active (T : ι → ι → ℝ) (i j : ι) := T i j ≠ 0

def Reciprocal (T : ι → ι → ℝ) : Prop := ∀ i j, Active T i j → 0 < T i j / T j i

def gain (T : ι → ι → ℝ) (i j : ι) := log (T i j / T j i)

structure Balanced (T : ι → ι → ℝ) (μ : ι → ℝ) : Prop where
  pos : Positive μ
  balance : ∀ i j, μ i * T i j = μ j * T j i

theorem Reciprocal.symmetric (h : Reciprocal T) : Symmetric (Active T) := by
  intro i j e hf
  have hp := h i j e
  rw [hf,div_zero] at hp
  exact (lt_irrefl _ hp)

theorem Balanced.symmetric (h : Balanced T μ) : Symmetric (Active T) := by
  intro i j e hf
  have hb := h.balance i j
  rw [hf,mul_zero] at hb
  exact mul_ne_zero (h.pos i).ne' e hb

theorem Balanced.ratio (h : Balanced T μ) {i j} (e : Active T i j) :
    T i j / T j i = μ j / μ i := by
  rw [div_eq_div_iff (h.symmetric e) (h.pos i).ne',mul_comm (T i j)]
  exact h.balance i j

theorem Balanced.reciprocal (h : Balanced T μ) : Reciprocal T := by
  intro i j e
  rw [h.ratio e]
  exact div_pos (h.pos j) (h.pos i)

theorem Balanced.potential (h : Balanced T μ) :
    Potential (Active T) (gain T) (fun i => log (μ i)) := by
  intro i j e
  rw [gain,h.ratio e,log_div (h.pos j).ne' (h.pos i).ne']

theorem Balanced.loops (h : Balanced T μ) : Conservative (Active T) (gain T) :=
  (conservative_iff h.symmetric).mpr ⟨_,h.potential⟩

/-- Both signs are allowed. A zero reverse response or an opposite sign
fails the local test, independently of the global circulation test. -/
theorem reconstruct_iff :
    (∃ μ, Balanced T μ) ↔ Reciprocal T ∧ Conservative (Active T) (gain T) := by
  constructor
  · rintro ⟨μ,h⟩
    exact ⟨h.reciprocal,h.loops⟩
  rintro ⟨hr,hc⟩
  obtain ⟨f,hf⟩ := (conservative_iff hr.symmetric).mp hc
  refine ⟨fun i => exp (f i),fun _ => exp_pos _,fun i j => ?_⟩
  by_cases e : Active T i j
  · have he := congrArg exp (hf i j e)
    rw [gain,exp_log (hr i j e),exp_sub,div_eq_div_iff (hr.symmetric e) (exp_pos _).ne'] at he
    exact (mul_comm _ _).trans he
  · have he : T j i = 0 := by_contra fun en => e (hr.symmetric en)
    have hz : T i j = 0 := not_ne_iff.mp e
    rw [he,hz,mul_zero,mul_zero]

theorem Balanced.scale (h : Balanced T μ) {c : ℝ} (hc : 0 < c) :
    Balanced T (fun i => c * μ i) :=
  ⟨fun i => mul_pos hc (h.pos i),fun i j => by rw [mul_assoc,h.balance,mul_assoc]⟩

/-- Independent components can retain independent scales. -/
theorem Balanced.relative (h : Balanced T μ) (k : Balanced T ν) {i j}
    (p : ReflTransGen (Active T) i j) : ν i / μ i = ν j / μ j := by
  apply along (fun v => ν v / μ v) _ p
  intro a b e
  have he := (h.ratio e).symm.trans (k.ratio e)
  rw [div_eq_div_iff (h.pos a).ne' (k.pos a).ne'] at he
  rw [div_eq_div_iff (h.pos a).ne' (h.pos b).ne',mul_comm (ν a),he]

theorem Balanced.proportional (h : Balanced T μ) (k : Balanced T ν)
    (hc : Connected (Active T)) : ∃ c : ℝ, 0 < c ∧ ∀ i, ν i = c * μ i := by
  cases isEmpty_or_nonempty ι with
  | inl h₀ => exact ⟨1,one_pos,fun i => isEmptyElim i⟩
  | inr h₀ =>
    obtain ⟨i⟩ := h₀
    refine ⟨ν i / μ i,div_pos (k.pos i) (h.pos i),fun j => ?_⟩
    rw [h.relative k (hc i j),div_mul_cancel₀ _ (h.pos j).ne']

/-- Passing to absolute response magnitudes preserves balance. -/
theorem Balanced.absolute (h : Balanced T μ) : Balanced (fun i j => |T i j|) μ :=
  ⟨h.pos,fun i j => by
    simpa only [abs_mul,abs_of_pos (h.pos _)] using congrArg abs (h.balance i j)⟩

theorem balanced_of_symmetric {D : ι → ι → ℝ} (hμ : Positive μ) (hs : ∀ i j, D i j = D j i) :
    Balanced (fun i j => D i j / μ i) μ :=
  ⟨hμ,fun i j => by rw [mul_div_cancel₀ _ (hμ _).ne',mul_div_cancel₀ _ (hμ _).ne',hs]⟩

end Distinctions.Capacity
