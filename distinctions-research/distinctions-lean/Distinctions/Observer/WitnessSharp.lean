module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Two sharp questions force the joint question

Only positivity on the four joint sectors is used. For positive matrices
whose sum vanishes on a subspace, both vanish there individually. Applying
this observation to both signs identifies the transported correlation.
-/
namespace Distinctions.Observer.Witness

open Matrix
noncomputable section
abbrev Mat (n : Type) := Matrix n n ℝ

variable {n : Type} [Fintype n] [DecidableEq n] {A B X Y K : Mat n}

structure Sharp (A : Mat n) : Prop where
  sym : A.IsHermitian
  sq : A * A = 1

theorem Sharp.neg (h : Sharp A) : Sharp (-A) :=
  ⟨h.sym.neg, by rw [neg_mul, mul_neg, neg_neg, h.sq]⟩

theorem Sharp.product (a : Sharp A) (b : Sharp B) (c : A*B = B*A) : Sharp (A*B) := by
  constructor
  · show (A * B)ᴴ = A * B
    rw [conjTranspose_mul, a.sym.eq, b.sym.eq, c]
  · rw [mul_assoc, ← mul_assoc B, ← c, mul_assoc A B B, b.sq, mul_one, a.sq]

omit [DecidableEq n] in
theorem halve (hs : A.IsHermitian) (h : (A + A).PosSemidef) : A.PosSemidef := by
  refine ⟨hs, fun v => ?_⟩
  have p := h.2 v
  rw [add_mulVec, dotProduct_add] at p
  change 0 ≤ (star v ⬝ᵥ A *ᵥ v) + (star v ⬝ᵥ A *ᵥ v) at p
  change (0 : ℝ) ≤ _
  linarith

theorem Sharp.sector (a : Sharp A) : (1 + A).PosSemidef := by
  have h : IsHermitian (1 + A) := isHermitian_one.add a.sym
  apply halve h
  have s : PosSemidef ((1 + A)ᴴ * (1 + A)) := posSemidef_iff_eq_transpose_mul_self.mpr ⟨_,rfl⟩
  rwa [h.eq, add_mul, one_mul, mul_add, mul_one, a.sq, add_comm A (1 : Mat n)] at s

theorem joint (a : Sharp A) (b : Sharp B) (c : A*B = B*A) :
    ((1+A)*(1+B)).PosSemidef := by
  have h : (1+A)*(1+B) = (1+B)*(1+A) := by
    simp only [add_mul, mul_add, one_mul, mul_one, c]
    abel
  have ha := a.sector.isHermitian
  have hb := b.sector.isHermitian
  apply halve
  · show ((1+A)*(1+B))ᴴ = _
    rw [conjTranspose_mul, ha.eq, hb.eq, h]
  have s := b.sector.conjTranspose_mul_mul_same (1 + A)
  have e : (1+A)*(1+A) = (1+A)+(1+A) := by
    rw [add_mul, one_mul, mul_add, mul_one, a.sq, add_comm A (1 : Mat n)]
  rw [ha.eq, h, mul_assoc, e, mul_add, ← h] at s
  exact s

theorem kill (x : X.PosSemidef) (y : Y.PosSemidef) (h : (X+Y)*K = 0) :
    X*K = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, zero_mulVec, ← x.dotProduct_mulVec_zero_iff]
  let u := K *ᵥ (Pi.single i (1 : ℝ))
  have e : (X+Y) *ᵥ u = 0 := by
    unfold u
    rw [mulVec_mulVec, h, zero_mulVec]
  have t := congrArg (dotProduct (star u)) e
  rw [add_mulVec, dotProduct_add, dotProduct_zero] at t
  have hx : (0 : ℝ) ≤ star u ⬝ᵥ X *ᵥ u := x.2 _
  have hy : (0 : ℝ) ≤ star u ⬝ᵥ Y *ᵥ u := y.2 _
  change star u ⬝ᵥ X *ᵥ u = 0
  linarith

structure Channel (n : Type) [Fintype n] [DecidableEq n] where
  Q : Mat n →ₗ[ℝ] Mat n
  unit : Q 1 = 1
  positive : ∀ {X}, PosSemidef X → PosSemidef (Q X)

namespace Channel
variable (T : Channel n)

theorem support (a : Sharp A) (b : Sharp B) (c : A*B = B*A) (u : T.Q A = A) :
    T.Q ((1+A)*(1+B))*A = T.Q ((1+A)*(1+B)) := by
  have d : A * (-B) = (-B) * A := by rw [mul_neg, neg_mul, c]
  have z : (1+A)*(1-A) = 0 := by
    rw [mul_sub, mul_one, add_mul, one_mul, a.sq, add_comm A, sub_self]
  have t := kill (K := 1-A) (T.positive (joint a b c)) (T.positive (joint a b.neg d))
  rw [← map_add, ← mul_add, show 1+B+(1+ -B) = (1 : Mat n)+1 by abel,
    mul_add, mul_one, map_add, map_add, T.unit, u, add_mul, z, add_zero] at t
  have e := t rfl
  rw [mul_sub, mul_one, sub_eq_zero] at e
  exact e.symm

theorem preserve (a : Sharp A) (b : Sharp B) (c : A*B = B*A)
    (u : T.Q A = A) (v : T.Q B = B) : T.Q (A*B) = A*B := by
  have p := T.support a b c u
  have m := T.support a.neg b (by rw [neg_mul, mul_neg, c]) (by rw [map_neg, u])
  rw [mul_neg, neg_eq_iff_eq_neg] at m
  have h := congrArg₂ HAdd.hAdd p m
  rw [← add_mul, ← map_add, ← add_mul, show 1+A+(1+ -A) = (1 : Mat n)+1 by abel,
    add_mul, one_mul, map_add, map_add, T.unit, v, add_mul, add_mul, one_mul, ← c] at h
  simp only [add_mul, mul_add, one_mul, mul_one, neg_mul, map_add, map_neg, T.unit, u, v] at h
  have d : T.Q (A*B) + T.Q (A*B) = A*B + A*B := by
    calc
      _ = (1+A+(B+T.Q (A*B)) + -(1+ -A+(B+ -T.Q (A*B)))) - (A+A) := by abel
      _ = _ := by rw [← h]; abel
  ext i j
  have e := congrArg (fun M : Mat n => M i j) d
  simp only [Matrix.add_apply] at e
  linarith

end Channel
end
end Distinctions.Observer.Witness
