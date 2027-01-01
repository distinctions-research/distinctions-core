module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Paying for each prepared pair once

Use a basis adapted to the two-spin decomposition at each rank.
Coordinate zero denotes the singlet. The remaining three coordinates
span the triplet. An amplitude can correlate every rank with every
other rank. It is supported on a demanded set exactly when all
coordinates outside the simultaneous singlet sector vanish.
-/

noncomputable section
namespace Distinctions.Observer.MotionRank

open Module
open scoped Classical

variable {I : Type}

abbrev Label (I : Type) := I → Fin 4
abbrev Spin (I : Type) := Label I → ℂ

variable [DecidableEq I]

/-- A basis label passes every test in the given set of ranks. -/
def Pass (s : Finset I) (w : Label I) := ∀ i ∈ s, w i = 0

def sector (s : Finset I) : Submodule ℂ (Spin I) where
  carrier := {ψ | ∀ w, ¬ Pass s w → ψ w = 0}
  zero_mem' _ _ := rfl
  add_mem' h g w hw := by rw [Pi.add_apply,h w hw,g w hw,add_zero]
  smul_mem' z _ h w hw := by rw [Pi.smul_apply,h w hw,smul_zero]

/-- Restriction to the free ranks is a bijection on passing labels. -/
def free (s : Finset I) :
    {w : Label I // Pass s w} ≃ ({i : I // i ∉ s} → Fin 4) where
  toFun w i := w.val i.val
  invFun f := ⟨fun i => if hi : i ∈ s then 0 else f ⟨i,hi⟩,by
    intro i hi
    simp [hi]⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · simp [hi,w.property i hi]
    simp [hi]
  right_inv f := by
    funext i
    simp [i.property]

/-- Arbitrary coherent amplitudes on the free labels are allowed. -/
def coords (s : Finset I) :
    sector s ≃ₗ[ℂ] ({w : Label I // Pass s w} → ℂ) where
  toFun ψ w := ψ.val w.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun w => if hw : Pass s w then f ⟨w,hw⟩ else 0,by
    intro w hw
    simp [hw]⟩
  left_inv ψ := by
    apply Subtype.ext
    funext w
    by_cases hw : Pass s w
    · simp [hw]
    simp [hw,ψ.property w hw]
  right_inv f := by
    funext w
    simp [w.property]

variable [Fintype I]

theorem dimension (s : Finset I) :
    finrank ℂ (sector s) = 4^(Fintype.card I - s.card) := by
  rw [(coords s).finrank_eq,finrank_pi,Fintype.card_congr (free s),Fintype.card_fun,
    Fintype.card_fin,Fintype.card_subtype_compl (fun i => i ∈ s)]
  simp

/-- Fraction of the ambient dimension. For an input proportional
to the identity this is the weight in the simultaneous sector. -/
theorem weight (s : Finset I) :
    (finrank ℂ (sector s) : ℚ) / (finrank ℂ (Spin I) : ℚ) = 1 / 4^s.card := by
  have hh : finrank ℂ (Spin I) = 4^Fintype.card I := by
    rw [finrank_pi,Fintype.card_fun,Fintype.card_fin]
  rw [dimension,hh,Nat.cast_pow,Nat.cast_pow]
  norm_num
  rw [← one_div]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [← pow_add,Nat.sub_add_cancel (Finset.card_le_univ s),one_mul]

end Distinctions.Observer.MotionRank
