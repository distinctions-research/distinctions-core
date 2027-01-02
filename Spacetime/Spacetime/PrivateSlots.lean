module

public import Spacetime.TwinPorts
public import Spacetime.ExactTransfer
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# A single live probe separates the two ports

Each site has two transported letters and two private letters. We take powers
on all eight letters before tracing. The private trace enters only in terms
where that site has exactly one contact. The argument allows independent
strengths for the two single-layer exchanges.
-/

@[expose] public section
noncomputable section
namespace ExchangeResponse.FixedProbe
open Matrix
open scoped Kronecker

abbrev Site := Cell × Cell
abbrev Basis := Site × Site
abbrev Local := Matrix Site Site ℂ
abbrev Op := Matrix Basis Basis ℂ

/-- The R wiring acts on ija, ijb, iab. -/
def move (t : Fin 3) (x : Site) : Site :=
  let ((i,j),a,b) := x
  let f := firstOutput
  match t.val with
  | 0 => ((f i j a, f j i a), f a i j, b)
  | 1 => ((f i j b, f j i b), a, f b i j)
  | _ => ((f i a b, j), f a i b, f b i a)

/-- Exchange i and a. This changes the missing triple from jab to ijb. -/
def roles : Equiv.Perm Site :=
  ⟨fun x => ((x.2.1,x.1.2),x.1.1,x.2.2),fun x => ((x.2.1,x.1.2),x.1.1,x.2.2),
    fun _ => rfl, fun _ => rfl⟩

def localR : Local := of fun x y =>
  ∑ t : Fin 3, ((if x = y then 1 else 0) - if move t x = y then 1 else 0)

def localS : Local := localR.submatrix roles roles

theorem same_local_moments (n : ℕ) : trace (localR ^ n) = trace (localS ^ n) := by
  have h : localS ^ n = (localR ^ n).submatrix roles roles := by
    induction n with
    | zero => ext i j; simp [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, localS, submatrix_mul_equiv]
  rw [h]
  exact (Equiv.sum_comp roles fun i => (localR ^ n) i i).symm

def reduceSite (A : Local) (x y : Cell) : ℂ := ∑ a : Cell, A (x,a) (y,a)

private def counts (e : Equiv.Perm Site) (x y : Cell) : ℕ :=
  ∑ a : Cell, ∑ t : Fin 3, if move t (e (x,a)) = e (y,a) then 1 else 0

private theorem private_sum (e : Equiv.Perm Site) (x y : Cell) :
    reduceSite (localR.submatrix e e) x y =
    (if x = y then 48 else 0) - (counts e x y : ℂ) := by
  simp only [reduceSite, localR, counts, Matrix.submatrix_apply, Matrix.of_apply,
    Finset.sum_sub_distrib, e.injective.eq_iff, Prod.mk.injEq, and_true, Nat.cast_sum,
    apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Cell]
  split <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem counts_R : ∀ x y : Cell, counts (Equiv.refl _) x y =
    if x = y then (if x.1 = x.2 then 15 else 23) else 0 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem counts_S : ∀ x y : Cell, counts roles x y =
    if x = y then (if x.1 = x.2 then 18 else 22) else 0 := by decide

theorem reduce_R (x y : Cell) :
    reduceSite localR x y = if x = y then 27 + 2 * excitation x else 0 := by
  have h := private_sum (Equiv.refl _) x y
  rw [counts_R] at h
  change reduceSite localR x y = _ at h
  rw [h]
  unfold excitation pair
  split_ifs <;> norm_num

theorem reduce_S (x y : Cell) :
    reduceSite localS x y = if x = y then 27 + excitation x else 0 := by
  rw [localS, private_sum, counts_S]
  unfold excitation pair
  split_ifs <;> norm_num
