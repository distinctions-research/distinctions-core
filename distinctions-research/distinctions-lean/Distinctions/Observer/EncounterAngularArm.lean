module

public import Distinctions.Observer.EncounterAngularAxes
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The portable angular register

The product of a scalar plus a Cartesian triplet with a scalar plus
a Cartesian angular vector has four blocks. They are represented as
a scalar A, two vectors B and C and a three by three tensor X.
The unit tensor in the invariant line is I / √3. Exchange that line
with A, exchange B with C, and fix the trace-free tensor.
-/

noncomputable section
namespace Distinctions.Observer.EncounterAngular

open Matrix Module
open scoped Matrix

abbrev Vec := Axis → ℂ
abbrev Arm := ℂ × Vec × Vec × Box
abbrev Live := ℂ × Vec × Vec × ℂ

def scale : ℂ := ↑(Real.sqrt (1/3))

theorem scale_real : star scale = scale := by simp [scale]
theorem scale_sq : scale * scale = 1/3 := by
  unfold scale
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
  norm_num

def scalar : Box := scale • (1 : Box)

def read (x : Box) : ℂ := scale * x.trace

theorem read_add (x y : Box) : read (x+y) = read x + read y := by
  simp [read,mul_add]

theorem read_smul (t : ℂ) (x : Box) : read (t • x) = t * read x := by
  simp only [read,trace_smul,smul_eq_mul]
  ring

theorem read_scalar : read scalar = 1 := by
  rw [scalar,read_smul]
  simp only [read,← mul_assoc,scale_sq,trace_one,Axis,Fintype.card_fin]
  norm_num

def move : Arm →ₗ[ℂ] Arm where
  toFun s := (read s.2.2.2,s.2.2.1,s.2.1,s.2.2.2+(s.1-read s.2.2.2) • scalar)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,read_add,add_sub_add_comm,add_smul]
    simp
    abel
  map_smul' k x := by
    simp [read_smul,smul_add,smul_smul,mul_sub]

theorem action (a : ℂ) (b c : Vec) (x : Box) :
    move (a,b,c,x) = (read x,c,b,x+(a-read x) • scalar) := rfl

theorem exchange_twice : Function.Involutive move := by
  rintro ⟨a,b,c,x⟩
  rw [action,action,read_add,read_smul,read_scalar,mul_one,add_sub_cancel]
  simp [add_assoc,← add_smul]

def form (x y : Arm) : ℂ :=
  star x.1 * y.1 + (star x.2.1 ⬝ᵥ y.2.1) + (star x.2.2.1 ⬝ᵥ y.2.2.1) +
    (x.2.2.2ᴴ * y.2.2.2).trace

theorem self_adjoint (x y : Arm) : form (move x) y = form x (move y) := by
  obtain ⟨a,b,c,m⟩ := x
  obtain ⟨d,e,f,n⟩ := y
  simp only [form,action,scalar,conjTranspose_add,conjTranspose_smul,conjTranspose_one,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    trace_add,trace_smul,smul_eq_mul,read,star_sub,StarMul.star_mul,scale_real,trace_conjTranspose]
  ring

theorem unitary (x y : Arm) : form (move x) (move y) = form x y := by
  rw [self_adjoint,exchange_twice y]

def rotate (r : Box) (s : Arm) : Arm :=
  (s.1,r *ᵥ s.2.1,r *ᵥ s.2.2.1,r * s.2.2.2 * rᵀ)

/-- This works for real orthogonal rotations embedded in complex
coordinates, and more generally for complex orthogonal matrices. -/
theorem equivariant (r : Box) (hr : rᵀ*r = 1) (hl : r*rᵀ = 1) (s : Arm) :
    move (rotate r s) = rotate r (move s) := by
  obtain ⟨a,b,c,m⟩ := s
  have h : read (r*m*rᵀ) = read m := by
    rw [read,trace_mul_cycle,hr,Matrix.one_mul]; rfl
  simp only [rotate,action,h,scalar,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,hl]

end Distinctions.Observer.EncounterAngular
