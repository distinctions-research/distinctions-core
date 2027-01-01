module

public import Distinctions.Observer.NoiseWord
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Three letters can be necessary on the Bloch ball

One generator dephases on the third axis. The other exchanges the third
and first axes and reverses the second, the Bloch action of a Hadamard
gate. Two letters still preserve an antipodal pair. The word consisting
of a dephasing, the rotation and another dephasing is exactly constant.
-/

noncomputable section
namespace Distinctions.Observer.NoiseWord.Example

open Module NNReal

abbrev Space := EuclideanSpace ℝ (Fin 3)

def xyz (x y z : ℝ) : Space := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x,y,z]

theorem lengths (x : Space) :
    ‖x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

def dephase : Space →ₗ[ℝ] Space where
  toFun x := xyz 0 0 (x 2)
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp [xyz]
  map_smul' := by
    intro c x
    ext i
    fin_cases i <;> simp [xyz]

def turn : Space →ₗ[ℝ] Space where
  toFun x := xyz (x 2) (-x 1) (x 0)
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp [xyz, add_comm]
  map_smul' := by
    intro c x
    ext i
    fin_cases i <;> simp [xyz]

theorem dephase_sq (x : Space) : ‖dephase x‖^2 = (x 2)^2 := by
  rw [lengths]
  simp [dephase, xyz]

theorem turn_sq (x : Space) : ‖turn x‖^2 = ‖x‖^2 := by
  rw [lengths, lengths]
  simp [turn, xyz]
  ring

/-- False means dephase, true means turn. -/
def device : Noise Bool Space where
  step i := (if i then turn else dephase).toAffineMap
  valid := by
    intro i x hx
    apply le_trans _ hx
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    cases i
    · change ‖dephase x‖^2 ≤ ‖x‖^2
      rw [dephase_sq, lengths]
      linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    · exact (turn_sq x).le

theorem reset (x : Space) : act device [false, true, false] x = 0 := by
  change dephase (turn (dephase x)) = 0
  ext i
  fin_cases i <;> simp [dephase, turn, xyz]

theorem axis_rank : finrank ℝ (intact device [false]) ≤ 1 := by
  let L : intact device [false] →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap.comp (intact device [false]).subtype
  have hinj : Function.Injective L := by
    intro x y he
    have hl : L (x-y) = 0 := by rw [map_sub, he, sub_self]
    have hn : ‖dephase (x-y)‖ = ‖(x-y : Space)‖ := (x-y).property
    have h := dephase_sq (x-y)
    change (x : Space) 2 - (y : Space) 2 = 0 at hl
    rw [hn, PiLp.sub_apply, hl, zero_pow (by decide : 2 ≠ 0)] at h
    exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h)))
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

private theorem survives (w : List Bool) (h : w.length ≤ 2) :
    ∃ x ∈ intact device w, x ≠ 0 := by
  have hz : xyz 0 0 1 ≠ 0 := by
    intro he
    have hh := congrArg (fun x : Space => x 2) he
    simp [xyz] at hh
  have hx : xyz 1 0 0 ≠ 0 := by
    intro he
    have hh := congrArg (fun x : Space => x 0) he
    simp [xyz] at hh
  have hd : dephase (xyz 0 0 1) = xyz 0 0 1 := rfl
  have ht : ‖turn (xyz 0 0 1)‖ = ‖xyz 0 0 1‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (turn_sq _)
  match w with
  | [] => exact ⟨xyz 0 0 1, rfl, hz⟩
  | [false] =>
    refine ⟨xyz 0 0 1, ?_, hz⟩
    change ‖dephase (xyz 0 0 1)‖ = ‖xyz 0 0 1‖
    rw [hd]
  | [true] =>
    refine ⟨xyz 0 0 1, ?_, hz⟩
    exact ht
  | [false,false] =>
    refine ⟨xyz 0 0 1, ?_, hz⟩
    change ‖dephase (dephase (xyz 0 0 1))‖ = ‖xyz 0 0 1‖
    rw [hd, hd]
  | [false,true] =>
    refine ⟨xyz 0 0 1, ?_, hz⟩
    change ‖turn (dephase (xyz 0 0 1))‖ = ‖xyz 0 0 1‖
    rw [hd, ht]
  | [true,false] =>
    refine ⟨_, ?_, hx⟩
    change ‖dephase (turn (xyz 1 0 0))‖ = ‖xyz 1 0 0‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [dephase_sq, lengths]
    simp [xyz, turn]
  | [true,true] =>
    refine ⟨_, ?_, hz⟩
    change ‖turn (turn (xyz 0 0 1))‖ = ‖xyz 0 0 1‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [turn_sq, turn_sq]
  | _ :: _ :: _ :: _ => simp at h

theorem minimum :
    IsLeast {n : ℕ | ∃ w : List Bool, w.length = n ∧ intact device w = ⊥} 3 := by
  constructor
  · refine ⟨[false,true,false], rfl, (Submodule.eq_bot_iff _).mpr ?_⟩
    intro x hx
    have hh := antipodes (act device [false,true,false]) x
    rw [reset, reset, dist_self, show ‖(act device [false,true,false]).linear x‖ = ‖x‖ from hx] at hh
    exact norm_eq_zero.mp (by linarith)
  · rintro n ⟨w,rfl,he⟩
    by_contra h
    obtain ⟨x,hx,hne⟩ := survives w (by omega)
    rw [he, Submodule.mem_bot] at hx
    exact hne hx

/-- Three is the optimal worst-case length in the one-axis theorem. -/
theorem shortest_contraction :
    IsLeast {n : ℕ | ∃ (w : List Bool) (q : ℝ≥0), w.length = n ∧
      ContractingWith q (act device w)} 3 := by
  constructor
  · obtain ⟨w,hw,he⟩ := minimum.1
    obtain ⟨q,hq⟩ := contracting device he
    exact ⟨w,q,hw,hq⟩
  · rintro n ⟨w,q,hw,hq⟩
    apply minimum.2
    refine ⟨w,hw,(Submodule.eq_bot_iff _).mpr ?_⟩
    intro x hx
    have hh := hq.2.dist_le_mul x 0
    rw [distance, sub_zero, dist_zero_right, show ‖(act device w).linear x‖ = ‖x‖ from hx] at hh
    by_contra hne
    have ht : (q : ℝ) < 1 := NNReal.coe_lt_coe.mpr hq.1
    exact not_le_of_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) ht) hh

end Distinctions.Observer.NoiseWord.Example
