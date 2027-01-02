module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Recursion XVIII, Learning §6. Sound finite stopping

Rows index observed windows, columns index unordered mark pairs. The
hypotheses record the action of the measured pair counts on the constant
table and on a hidden score. There is no support or sampling hypothesis
in this finite implication. Almost sure termination is a separate issue.
-/
@[expose] public section
namespace RankReader
open Module

variable {I W : Type*}
variable (A : (I → ℚ) →ₗ[ℚ] (W → ℚ)) (H : I → ℚ) (a : I) (t c : ℚ)

/-- H evaluates to one on a known diagonal coordinate a. Every window
has total pair count t and the same hidden count c. -/
structure Counts : Prop where
  unit : A 1 = t • (1 : W → ℚ)
  hidden : A H = c • (1 : W → ℚ)
  anchor : H a = 1
  total : t ≠ 0
  proper : c ≠ t

namespace Counts
variable {A H a t c}

theorem centered (h : Counts A H a t c) :
    A (t • H - c • (1 : I → ℚ)) = 0 ∧ t • H - c • (1 : I → ℚ) ≠ 0 := by
  constructor
  · rw [map_sub,map_smul,map_smul,h.hidden,h.unit,smul_comm,sub_self]
  · intro he
    have e := congrFun he a
    simp [h.anchor] at e
    exact h.proper (sub_eq_zero.mp e).symm

variable [Fintype I]

theorem alive (h : Counts A H a t c) :
    finrank ℚ (LinearMap.range A) < Fintype.card I := by
  have add := LinearMap.finrank_range_add_finrank_ker A
  rw [finrank_pi] at add
  have hk : 0 < finrank ℚ (LinearMap.ker A) := by
    let z : LinearMap.ker A := ⟨_,h.centered.1⟩
    have hn : z ≠ 0 := fun e => h.centered.2 (congrArg Subtype.val e)
    have : Nontrivial (LinearMap.ker A) := ⟨z,0,hn⟩
    exact finrank_pos
  omega

/-- Decode all equality tests on the hidden score table. This even works
for nonbinary scores, and does not need the values of t and c to decode. -/
theorem decoded (h : Counts A H a t c)
    (rank : finrank ℚ (LinearMap.range A) + 1 = Fintype.card I)
    (D : I → ℚ) (zero : A D = 0) (nz : D ≠ 0) (i j : I) :
    D i = D j ↔ H i = H j := by
  have add := LinearMap.finrank_range_add_finrank_ker A
  rw [finrank_pi] at add
  have dim : finrank ℚ (LinearMap.ker A) = 1 := by omega
  let z : LinearMap.ker A := ⟨_,h.centered.1⟩
  have hn : z ≠ 0 := fun e => h.centered.2 (congrArg Subtype.val e)
  obtain ⟨r,he⟩ := (finrank_eq_one_iff_of_ne_zero' z hn).mp dim ⟨D,zero⟩
  have eq : r • (t • H - c • (1 : I → ℚ)) = D := congrArg Subtype.val he
  have nr : r ≠ 0 := by rintro rfl; exact nz (eq.symm.trans (zero_smul _ _))
  rw [← eq]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply,smul_eq_mul,
    mul_right_inj' nr,sub_left_inj,mul_right_inj' h.total]

/-- If only one framing still has deficient row rank, it must be the
actual framing. Only the true framing needs to satisfy the count law. -/
theorem frame {B : Type*} {rows : B → (I → ℚ) →ₗ[ℚ] (W → ℚ)}
    {trueFrame picked : B} (h : Counts (rows trueFrame) H a t c)
    (others : ∀ b, b ≠ picked → finrank ℚ (LinearMap.range (rows b)) = Fintype.card I) :
    trueFrame = picked := by
  by_contra bad
  exact h.alive.ne (others _ bad)

end Counts
end RankReader
