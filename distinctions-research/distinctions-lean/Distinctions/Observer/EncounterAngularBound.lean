module

public import Distinctions.Observer.EncounterAngularAxes
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-!
# Why three angular modes on each route cannot work

On a pair of failed spin inputs an exact conversion to two singlets
must send the nine Cartesian amplitudes injectively into the two
angular registers. For identical portable registers the rotation on
both factors is the same. Projection to the scalar launch on one
factor commutes with every rotation. Exchanging the factors also
commutes with every rotation, yet these two operations fail to
commute with each other. Thus the nine dimensional output available
with three modes cannot be filled by the nine dimensional input.
A joint converter is allowed throughout the argument.
-/

noncomputable section
namespace Distinctions.Observer.EncounterAngular

open Matrix Module

abbrev Pair (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Scalar launch on the first coordinate, in an adapted basis. -/
def headProj (d : ℕ) : Pair d := Matrix.of fun i j =>
  if i.val = 0 ∧ j.val = 0 then 1 else 0

/-- A single rotation on both angular factors with an invariant
scalar line and invariant orthogonal complement. -/
def Matches {d : ℕ} (W : Box → Pair d) (g : Box → Box) : Prop :=
  ∃ R : Pair d, headProj d * R = R * headProj d ∧
    ∀ x, W (g x) = R * W x * Rᵀ

structure Transfers {d : ℕ} (W : Box →ₗ[ℂ] Pair d) : Prop where
  faithful : Function.Injective W
  turn : ∀ r, Matches W (half r)
  swap : ∀ a b, Matches W (permute a b)

def rowZero : Box →ₗ[ℂ] Box := LinearMap.mulLeft ℂ (headProj 3)

def exchange : Box →ₗ[ℂ] Box where
  toFun x := xᵀ
  map_add' := by intro x y; rfl
  map_smul' := by intro k x; rfl

def Respects (T : Box →ₗ[ℂ] Box) := ∀ R : Box, headProj 3 * R = R * headProj 3 →
  ∀ x : Box, T (R * x * Rᵀ) = R * T x * Rᵀ

theorem row_equivariant : Respects rowZero := by
  intro R h x
  change headProj 3 * (R * x * Rᵀ) = R * (headProj 3 * x) * Rᵀ
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.mul_assoc R (headProj 3)]

theorem exchange_equivariant : Respects exchange := by
  intro R _ x
  change (R * x * Rᵀ)ᵀ = R * xᵀ * Rᵀ
  rw [transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem conflict :
    rowZero (exchange (unit 1 0)) ≠ exchange (rowZero (unit 1 0)) := by
  intro h
  have eq := congrArg (fun a : Box => a 0 1) h
  change (headProj 3 * (unit 1 0)ᵀ) 0 1 = (headProj 3 * unit 1 0) 1 0 at eq
  norm_num [Matrix.mul_apply,Fin.sum_univ_succ,headProj,unit] at eq

def pull (e : Box ≃ₗ[ℂ] Box) (T : Box →ₗ[ℂ] Box) : Box →ₗ[ℂ] Box :=
  e.symm.toLinearMap.comp (T.comp e.toLinearMap)

theorem through {T : Box →ₗ[ℂ] Box} (ht : Respects T) {e : Box ≃ₗ[ℂ] Box}
    {g : Box → Box} (hg : Matches (d := 3) e g) (x : Box) :
    pull e T (g x) = g (pull e T x) := by
  obtain ⟨R,hr,h⟩ := hg
  apply e.injective
  change e (e.symm (T (e (g x)))) = e (g (e.symm (T (e x))))
  rw [e.apply_symm_apply,h,h,e.apply_symm_apply,ht _ hr]

theorem too_small (W : Box →ₗ[ℂ] Pair 3) (h : Transfers W) : False := by
  let e : Box ≃ₗ[ℂ] Box :=
    LinearEquiv.ofBijective W ⟨h.faithful,LinearMap.injective_iff_surjective.mp h.faithful⟩
  have inv {T : Box →ₗ[ℂ] Box} (ht : Respects T) : Invariant (pull e T) :=
    ⟨fun r => through ht (h.turn r),fun a b => through ht (h.swap a b)⟩
  have he := commutant (inv row_equivariant) (inv exchange_equivariant) (e.symm (unit 1 0))
  apply conflict
  have eq := congrArg e he
  simpa [pull] using eq

theorem minimum {d : ℕ} {W : Box →ₗ[ℂ] Pair d} (h : Transfers W) : 4 ≤ d := by
  have f := LinearMap.finrank_le_finrank_of_injective h.faithful
  simp only [Box,Pair,Axis,Module.finrank_matrix,Fintype.card_fin,finrank_self,mul_one] at f
  by_contra! hd
  have hl : 3 ≤ d := by
    by_contra! hn
    have hh := Nat.mul_le_mul (show d ≤ 2 by omega) (show d ≤ 2 by omega)
    omega
  obtain rfl : d = 3 := by omega
  exact too_small W h

end Distinctions.Observer.EncounterAngular
