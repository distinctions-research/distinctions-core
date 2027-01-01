module

public import Distinctions.Observer.PartnerChange
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

/-!
# Which coordinates record a four-spin contact?

The six weight-two words form three complementary pairs. A slot
names the other spin paired with port zero. A Boolean chooses
whether this pair or its complement is occupied. A singlet has
weight two and is killed by the total lowering operator. The four
lowered entries are the sums of amplitudes through each site.

The formulas here use the same scaling on the symmetric input and
the antisymmetric output. In normalized pair bases the contact
therefore gives exactly the three signs below.
-/

noncomputable section
namespace Distinctions.Observer.Refill

open Finset

abbrev Port := Fin 4
abbrev Slot := Fin 3
abbrev Vec := Slot → ℂ
abbrev Box := Matrix Slot Slot ℂ

def inside (i : Port) (k : Slot) : Bool :=
  decide (i.val = 0 ∨ i.val = k.val + 1)

def lower (z : Slot → Bool → ℂ) (i : Port) : ℂ :=
  ∑ k, z k (inside i k)

def Plane (x : Vec) : Prop := ∑ k, x k = 0

theorem lowered (z : Slot → Bool → ℂ) :
    (∀ i, lower z i = 0) ↔ ∃ x, Plane x ∧ ∀ k t, z k t = x k := by
  constructor
  · intro h
    have a := h 0
    have b := h 1
    have c := h 2
    have d := h 3
    simp only [lower,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at a b c d
    change z 0 true + (z 1 true + z 2 true) = 0 at a
    change z 0 true + (z 1 false + z 2 false) = 0 at b
    change z 0 false + (z 1 true + z 2 false) = 0 at c
    change z 0 false + (z 1 false + z 2 true) = 0 at d
    refine ⟨fun k => z k true,?_,?_⟩
    · simpa [Plane,Fin.sum_univ_succ] using a
    intro k t
    cases t
    · fin_cases k
      · change z 0 false = z 0 true
        linear_combination (-a-b+c+d)/2
      · change z 1 false = z 1 true
        linear_combination (-a+b-c+d)/2
      · change z 2 false = z 2 true
        linear_combination (-a+b+c-d)/2
    · rfl
  · rintro ⟨x,hx,h⟩ i
    simpa [lower,h] using hx

def sign (i : Port) (k : Slot) : ℂ := if inside i k then 1 else -1

def emit (i : Port) (x : Vec) : Vec := fun k => sign i k * x k

/-- Choosing the eigenvalue +1 on occupied sites fixes the common phase. -/
theorem pauli (i : Port) (x : Vec) (k : Slot) (t : Bool) :
    (if inside i k = t then (1:ℂ) else -1) * x k =
      if t then emit i x k else -(emit i x k) := by
  cases t <;> cases e : inside i k <;> simp [emit,sign,e]

@[simp] theorem star_sign (i : Port) (k : Slot) : star (sign i k) = sign i k := by
  unfold sign
  split <;> simp

@[simp] theorem sign_sq (i : Port) (k : Slot) : sign i k * sign i k = 1 := by
  unfold sign
  split <;> simp

theorem restore (i : Port) (x : Vec) : emit i (emit i x) = x := by
  ext k
  simp [emit,← mul_assoc]

theorem columns (k l : Slot) :
    ∑ i, sign i k * sign i l = if k = l then 4 else 0 := by
  fin_cases k <;> fin_cases l <;> norm_num [sign,inside,Fin.sum_univ_succ]

/-- A uniform forgotten port destroys exactly the off-diagonal
entries, including those of arbitrary cross terms. -/
theorem dephase (x y : Vec) (k l : Slot) :
    (∑ i, emit i x k * star (emit i y l)) / 4 =
      if k = l then x k * star (y k) else 0 := by
  have h (i : Port) : emit i x k * star (emit i y l) =
      sign i k * sign i l * (x k * star (y l)) := by
    simp only [emit,star_mul,star_sign]
    ring
  simp only [h,← sum_mul,columns]
  by_cases he : k = l
  · subst l; simp
  · simp [he]

/-- Compression of a coordinate vector onto the singlet plane. -/
def vertex (k : Slot) : Vec := fun l => (if k = l then 1 else 0) - 1/3

theorem vertex_plane (k : Slot) : Plane (vertex k) := by
  unfold Plane vertex
  rw [sum_sub_distrib,sum_const]
  simp

theorem evaluation (k : Slot) {x : Vec} (hx : Plane x) :
    star (vertex k) ⬝ᵥ x = x k := by
  unfold Plane at hx
  simp [vertex,dotProduct,apply_ite star,sub_mul,ite_mul,sum_sub_distrib,← mul_sum,hx]

/-- The three effects have squared length 2/3 and mutual overlap -1/3. -/
theorem trine (k l : Slot) :
    star (vertex k) ⬝ᵥ vertex l = if k = l then 2/3 else -1/3 := by
  rw [evaluation _ (vertex_plane _)]
  by_cases he : k = l
  · subst l; norm_num [vertex]
  · norm_num [vertex,he,Ne.symm he]

theorem measurement {x y : Vec} (hx : Plane x) (hy : Plane y) (k l : Slot) :
    (∑ i, emit i x k * star (emit i y l)) / 4 =
      if k = l then (star (vertex k) ⬝ᵥ x) * star (star (vertex k) ⬝ᵥ y) else 0 := by
  rw [dephase,evaluation _ hx,evaluation _ hy]

end Distinctions.Observer.Refill
