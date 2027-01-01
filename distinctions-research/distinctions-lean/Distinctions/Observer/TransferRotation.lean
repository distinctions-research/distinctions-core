module

public import Distinctions.Observer.TransferBound
public import Distinctions.Observer.TransferUnitary
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp transfer on one carrier qubit

Rotate only the 01 and 10 input states. The exposed qubit is measured
in the computational basis to predict the incoming bit. In the other
experiment the old qubit is returned with the identity decoder.
-/

noncomputable section
namespace Distinctions.Observer.Transfer.Rotation

open Matrix
open scoped Matrix

/-- x is the incoming bit, y the outgoing one. Rows and columns inside
each block are the new and old states of the carrier, respectively. -/
def block (c s : ℝ) (x y : Bool) : Box Bool :=
  Matrix.of fun i j =>
    if y = x then (if i = j then (if i = x then 1 else (c : ℂ)) else 0)
    else if i = x ∧ j = y then (if x then -(s : ℂ) else (s : ℂ)) else 0

def guess (x : Bool) : Box Bool :=
  Matrix.of fun i j => if i = x ∧ j = x then 1 else 0

def decoder (_ : Unit) : Box Bool := 1

variable (c s : ℝ)

theorem columns (h : c^2+s^2 = 1) (x z : Bool) :
    ∑ y, (block c s x y)ᴴ * block c s z y = if x = z then 1 else 0 := by
  have hc : (c : ℂ)*(c : ℂ)+(s : ℂ)*(s : ℂ) = 1 := by
    rw [← sq,← sq]
    exact_mod_cast h
  ext i j
  cases x <;> cases z <;> cases i <;> cases j <;>
    simp [block,Fintype.sum_bool,mul_apply,one_apply,add_comm,hc] <;>
    first | exact hc | ring1

theorem rows (h : c^2+s^2 = 1) (y z : Bool) :
    ∑ x, block c s x y * (block c s x z)ᴴ = if y = z then 1 else 0 := by
  have hc : (c : ℂ)*(c : ℂ)+(s : ℂ)*(s : ℂ) = 1 := by
    rw [← sq,← sq]
    exact_mod_cast h
  ext i j
  cases y <;> cases z <;> cases i <;> cases j <;>
    simp [block,Fintype.sum_bool,mul_apply,one_apply,add_comm,hc] <;>
    first | exact hc | ring1

theorem project (x : Bool) : Sharp (guess x) := by
  constructor <;> ext i j <;> cases i <;> cases j <;> cases x <;>
    simp [guess,mul_apply,Fintype.sum_bool]

theorem complete : guess false + guess true = 1 := by
  ext i j
  cases i <;> cases j <;> simp [guess,one_apply]

theorem decision (x : Bool) : weight (block c s x) (guess x) = 1+s^2 := by
  cases x <;>
    simp [weight,output,trace,diag,guess,block,mul_apply,Fintype.sum_bool] <;> ring

theorem recovery (x : Bool) : score (block c s x) decoder = (1+c)^2 := by
  cases x <;>
    simp [score,decoder,Fintype.sum_prod_type,Fintype.sum_bool,trace,diag,block,
      ← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      sq_abs]
  ring

theorem decoder_valid : Complete decoder := by
  simp [Complete,decoder]

/-- Average over both inputs and the tracial old qubit. -/
def success := (weight (block c s false) (guess false) +
  weight (block c s true) (1 - guess false))/4

def retained := (score (block c s false) decoder + score (block c s true) decoder)/8

theorem performance :
    success c s = (1+s^2)/2 ∧ retained c s = (1+c)^2/4 := by
  have h : (1:Box Bool) - guess false = guess true := by
    rw [sub_eq_iff_eq_add,add_comm,complete]
  rw [success,retained,h,decision,decision,recovery,recovery]
  constructor <;> ring

/-- Every success probability from one half through one is attained on
the boundary, with the same identity decoder in both branches. -/
theorem attain (p : ℝ) (hl : 1/2 ≤ p) (hu : p ≤ 1) :
    ∃ c s : ℝ, c^2+s^2 = 1 ∧ success c s = p ∧
      retained c s = (1 + Real.sqrt (2-2*p))^2/4 := by
  refine ⟨Real.sqrt (2-2*p),Real.sqrt (2*p-1),?_,?_,(performance _ _).2⟩
  · rw [Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith)]
    ring
  · rw [(performance _ _).1,Real.sq_sqrt (by linarith)]
    ring

def joint : Box (Bool × Bool) :=
  Matrix.of fun out inp => block c s inp.1 out.1 out.2 inp.2

theorem unitary (h : c^2+s^2 = 1) :
    (joint c s)ᴴ * joint c s = 1 ∧ joint c s * (joint c s)ᴴ = 1 := by
  constructor
  · apply Matrix.ext
    rintro ⟨x,i⟩ ⟨z,j⟩
    have hk := congrArg (fun M : Box Bool => M i j) (columns c s h x z)
    simp only [Matrix.sum_apply,mul_apply,conjTranspose_apply] at hk
    simp only [joint,mul_apply,conjTranspose_apply,of_apply,Fintype.sum_prod_type]
    rw [hk]
    by_cases hx : x=z <;> simp [hx,one_apply]
  · apply Matrix.ext
    rintro ⟨x,i⟩ ⟨z,j⟩
    have hk := congrArg (fun M : Box Bool => M i j) (rows c s h x z)
    simp only [Matrix.sum_apply,mul_apply,conjTranspose_apply] at hk
    simp only [joint,mul_apply,conjTranspose_apply,of_apply,Fintype.sum_prod_type]
    rw [hk]
    by_cases hx : x=z <;> simp [hx,one_apply]

theorem miss_eq (h : c^2+s^2 = 1) :
    (weight (block c s false) (1-guess false) +
     weight (block c s true) (guess false))/4 = 1-success c s := by
  rw [(performance _ _).1,show (1:Box Bool)-guess false = guess true from
    sub_eq_iff_eq_add.mpr ((add_comm _ _).trans complete).symm]
  simp [weight,output,trace,diag,guess,block,mul_apply,Fintype.sum_bool]
  nlinarith

/-- Saturation expressed in the same blocks and normalizations as the
general upper bound. One projective decision and one channel work for
the entire curve, including both endpoints. -/
theorem boundary (p : ℝ) (hl : 1/2 ≤ p) (hu : p ≤ 1) :
    ∃ U : Box (Bool × Bool), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Sharp (guess false) ∧
      Complete decoder ∧
      miss (blocks U false) (blocks U true) (guess false) = 1-p ∧
      bell (blocks U false) (blocks U true) decoder = (1+Real.sqrt (2-2*p))^2/4 := by
  obtain ⟨a,b,h,hs,hr⟩ := attain p hl hu
  refine ⟨joint a b,(unitary a b h).1,(unitary a b h).2,project false,decoder_valid,?_,?_⟩
  · rw [miss,Fintype.card_bool,show 2 * ((2:ℕ):ℝ) = 4 by norm_num,← hs]
    exact miss_eq a b h
  · rw [bell,Fintype.card_bool,show 2 * ((2:ℕ):ℝ)^2 = 8 by norm_num]
    exact hr

end Distinctions.Observer.Transfer.Rotation
