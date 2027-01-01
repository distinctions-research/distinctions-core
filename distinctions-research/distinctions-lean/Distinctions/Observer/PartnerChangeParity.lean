module

public import Distinctions.Observer.PartnerChangeCycles

@[expose] public section

/-!
# Recovering the two sectors from a physical parity readout

Use the parity eigenbases for the two inputs and the measured cell.
Only one output bit is tested. Normalized columns alone force the
equal masses in its two sectors. A controlled bit flip gives equality
on every alternating cycle, with no phase cancellation between cycles.
-/

noncomputable section
namespace Distinctions.Observer.PartnerChange

open Matrix Finset
open scoped Matrix

abbrev Pair := Bool × Bool

/-- Rows and columns each group an input reference with its own cell. -/
def choi (W : Tensor Pair) : Tensor Pair :=
  Matrix.of fun i j => W (i.2,j.2) (i.1,j.1) / 2

def Parity (W : Tensor Pair) : Prop :=
  ∀ x y a b, a ≠ (x ^^ y) → W (a,b) (x,y) = 0

def Columns (W : Tensor Pair) : Prop := ∀ x, ∑ u, ‖W u x‖^2 = 1

theorem BasisChange.columns {W : Tensor Pair} (h : BasisChange W) : Columns W := by
  intro x
  have e := congrArg (fun M : Tensor Pair => M x x) h.left
  apply Complex.ofReal_injective
  simpa only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.ofReal_sum,
    Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Matrix.one_apply_eq, Complex.ofReal_one] using e

private theorem sector {W : Tensor Pair} (hc : Columns W) (x y : Bool) :
    (∑ a, ∑ b, ‖choi W (x,a) (y,b)‖^2) = 1/4 := by
  have h := hc (x,y)
  rw [Fintype.sum_prod_type] at h
  norm_num [choi, norm_div, div_pow, Fintype.sum_bool] at h ⊢
  linarith

theorem balanced {W : Tensor Pair} (hc : Columns W) (hp : Parity W) :
    Balanced (choi W) := by
  suffices h : Balanced (choi W)ᴴ by simpa using h.adjoint
  refine ⟨Prod.fst,fun i => i.1 ^^ i.2,?_,?_⟩
  · rintro ⟨y,b⟩ ⟨x,a⟩ h
    have hn : a ≠ (x ^^ y) := by
      change y ≠ (x ^^ a) at h
      intro he
      exact h (by rw [he]; cases x <;> cases y <;> rfl)
    simp [choi,hp x y a b hn]
  · intro y
    simp only [part, Fintype.sum_prod_type, conjTranspose_apply,norm_star]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', mem_univ, if_true]
    rw [Finset.sum_comm]
    refine (sum_congr rfl fun x _ => ?_).trans (show (∑ _x : Bool, (1/4:ℝ)) = 1/2 by
      rw [Fintype.sum_bool]; norm_num)
    rw [Finset.sum_comm, sector hc]

/-- Independent changes of local coordinates may be made on each pair. -/
theorem parity_tensor {W U V : Tensor Pair} (hw : BasisChange W)
    (hp : Parity W) (hu : BasisChange U) (hv : BasisChange V) :
    Admissible (U * choi W * V) :=
  ⟨U,choi W,V,hu,balanced hw.columns hp,hv,rfl⟩

/-- The second bit controls a flip of the first, leaving the parity in
the first cell and leaving the second cell unchanged. -/
def flip : Tensor Pair :=
  Matrix.of fun u x => if u = (x.1 ^^ x.2,x.2) then 1 else 0

theorem flip_unitary : BasisChange flip := by
  constructor <;> ext ⟨a,b⟩ ⟨x,y⟩ <;>
    cases a <;> cases b <;> cases x <;> cases y <;>
    simp [mul_apply,flip,Fintype.sum_prod_type,Fintype.sum_bool,Matrix.one_apply]

theorem flip_parity : Parity flip := by
  intro x y a b h
  simp [flip,h]

theorem flip_balanced : Balanced (choi flip) :=
  balanced flip_unitary.columns flip_parity

end Distinctions.Observer.PartnerChange
