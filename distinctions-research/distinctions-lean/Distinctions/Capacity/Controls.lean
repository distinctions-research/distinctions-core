module

public import Distinctions.Capacity.Probe

@[expose] public section

/-!
# Controls for the signed transport test

A wrongly oriented triangle passes all local checks. Conversely,
a negative but balanced response fails as a positive transport law.
Disconnected components can conceal an arbitrary mismatch of volumes.
-/
noncomputable section
namespace Distinctions.Capacity
open Relation

def triangle (r : ℝ) (i j : Fin 3) : ℝ := if i = 0 ∧ j = 1 then r else 1

theorem triangle_control {r : ℝ} (hp : 0 < r) (hn : r ≠ 1) :
    Reciprocal (triangle r) ∧ ¬Conservative (Active (triangle r)) (gain (triangle r)) := by
  have ht (i j : Fin 3) : 0 < triangle r i j := by
    unfold triangle
    split
    · exact hp
    · exact zero_lt_one
  have hr : Reciprocal (triangle r) := fun i j _ => div_pos (ht i j) (ht j i)
  refine ⟨hr,fun hc => ?_⟩
  obtain ⟨μ,h⟩ := reconstruct_iff.mpr ⟨hr,hc⟩
  have a := h.balance 0 1
  have b := h.balance 1 2
  have c := h.balance 2 0
  norm_num [triangle] at a b c
  apply hn
  apply mul_left_cancel₀ (h.pos 0).ne'
  rw [mul_one]
  exact a.trans (b.trans c)

theorem signed_control :
    ∃ T : Bool → Bool → ℝ, Balanced T (fun _ => 1) ∧ ¬ Rates T ∧ Rates (auxiliary T) := by
  refine ⟨fun _ _ => -1,⟨fun _ => zero_lt_one,fun _ _ => rfl⟩,?_,
    fun _ _ _ => abs_nonneg _⟩
  exact fun h => (by norm_num : ¬(0:ℝ) ≤ -1) (h true false (by decide))

/-- Two genuine two-site probes, with independently rescaled total masses. -/
theorem disconnected_control :
    ∃ (T : Bool × Bool → Bool × Bool → ℝ) (μ p : Bool × Bool → ℝ),
      Rates T ∧ Balanced T μ ∧ Positive p ∧
      (∀ i, ∃ j, i ≠ j ∧ Active T i j) ∧ dissipation T μ p = 0 ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ i, p i = c * μ i := by
  let T (i j : Bool × Bool) : ℝ := if i.1 = j.1 then 1 else 0
  let p (i : Bool × Bool) : ℝ := if i.1 then 1 else 2
  have hr : Rates T := by intro i j _; unfold T; split <;> norm_num
  have hm : Balanced T (fun _ => 1) := by
    refine ⟨fun _ => zero_lt_one,fun i j => ?_⟩
    simp [T,eq_comm]
  have hp : Balanced T p := by
    refine ⟨fun i => ?_,fun i j => ?_⟩
    · unfold p; split <;> norm_num
    by_cases h : i.1 = j.1
    · simp [p,T,h]
    · simp [T,h,Ne.symm h]
  refine ⟨T,_,p,hr,hm,hp.pos,?_,(hm.dissipation_zero_iff hr hp.pos).mpr hp,?_⟩
  · rintro ⟨x,y⟩
    exact ⟨(x,!y),by cases y <;> simp,by simp [Active,T]⟩
  rintro ⟨c,_,e⟩
  have a := e (true,true)
  have b := e (false,false)
  norm_num [p] at a b
  linarith

end Distinctions.Capacity
