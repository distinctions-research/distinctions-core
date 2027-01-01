module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-!
# Two four-level lenders

Each diagonal vector and each symmetric combination has sign plus.
Each antisymmetric one has sign minus. In the following table each
row pairs two directions of one sign. An arbitrary two-by-two
operation within a row respects exchange of the lenders.
-/

noncomputable section
namespace Distinctions.Observer.EncounterLoan

abbrev Letter := Fin 4
abbrev Pair := Letter × Letter
abbrev Slot := Fin 8 × Fin 2
abbrev Amplitudes := Pair → ℂ
abbrev Sectors := Fin 8 → Fin 2 → ℂ

def slots (s : Slot) : Pair :=
  (!![(0,0),(1,1);(2,2),(3,3);(0,1),(0,2);(0,3),(1,2);
     (1,3),(2,3);(1,0),(2,0);(3,0),(2,1);(3,1),(3,2)] : Matrix (Fin 8) (Fin 2) Pair) s.1 s.2

set_option maxHeartbeats 800000 in
theorem bijection : Function.Bijective slots := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

def basis : Slot ≃ Pair := Equiv.ofBijective slots bijection

theorem parity : ∀ i : Fin 8, ∀ j : Fin 2,
    ((slots (i,j)).2 < (slots (i,j)).1 ↔ 5 ≤ i.val) := by decide

def mix (w : Amplitudes) (p : Pair) : ℂ :=
  if p.1 < p.2 then (w p + w p.swap) / (Real.sqrt 2 : ℂ)
  else if p.2 < p.1 then (w p.swap - w p) / (Real.sqrt 2 : ℂ) else w p

theorem undo_mix (w : Amplitudes) : mix (mix w) = w := by
  have he : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h
    rw [h] at he
    norm_num at he
  funext p
  rcases lt_trichotomy p.1 p.2 with h|h|h
  · simp only [mix,Prod.fst_swap,Prod.snd_swap,Prod.swap_swap,if_pos h,if_neg (lt_asymm h)]
    field_simp
    linear_combination -w p * he
  · simp [mix,h]
  · simp only [mix,Prod.fst_swap,Prod.snd_swap,Prod.swap_swap,if_pos h,if_neg (lt_asymm h)]
    field_simp
    linear_combination -w p * he

def encode (w : Amplitudes) : Sectors := fun i j => mix w (slots (i,j))
def decode (w : Sectors) : Amplitudes :=
  mix (fun p => w (basis.symm p).1 (basis.symm p).2)

theorem restore (w : Amplitudes) : decode (encode w) = w := by
  have e (p : Pair) : encode w (basis.symm p).1 (basis.symm p).2 = mix w p :=
    congrArg (mix w) (basis.apply_symm_apply p)
  unfold decode
  simp only [e]
  exact undo_mix w

theorem swap (w : Amplitudes) (i : Fin 8) (j : Fin 2) :
    encode (fun p => w p.swap) i j = if 5 ≤ i.val then -encode w i j else encode w i j := by
  unfold encode
  simp only [← parity i j]
  generalize slots (i,j) = p
  rcases p with ⟨a,b⟩
  rcases lt_trichotomy a b with h|h|h
  · simp [mix,h,lt_asymm h,add_comm]
  · simp [mix,h]
  · simp [mix,h,lt_asymm h]
    ring

end Distinctions.Observer.EncounterLoan
