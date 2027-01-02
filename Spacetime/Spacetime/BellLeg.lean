module

public import Spacetime.CubicCover

@[expose] public section

/-!
# Competing Bell tests on a shared leg

A common orthogonal decomposition exposes one slot and two candidate
partners. The two successful vectors are constant along different Bell
diagonals. Only the triple diagonal contributes to their inner product.
All other degrees of freedom can be kept in the vector-valued entries.
-/

namespace Turns
open Finset SimpleGraph
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pairwise coordinate witness for competing Bell ranges. The first index
is shared. Spectator vectors can be embedded back into H. We only ask for
the inner products to be preserved, not for a tensor factorization of H. -/
def SharedLeg (m : ℕ) (u w : H) : Prop :=
  ∃ (C : H → Fin m → Fin m → Fin m → H) (a b : Fin m → H),
    (∀ x y, ⟪x,y⟫ = ∑ i, ∑ j, ∑ k, ⟪C x i j k, C y i j k⟫) ∧
    (∀ i j k, C u i j k = if i = j then a k else 0) ∧
    (∀ i j k, C w i j k = if i = k then b j else 0)

/-- The bound is 1/m for m levels. There is no product-norm hypothesis. -/
theorem shared_leg_bound {m : ℕ} {u w : H} (leg : SharedLeg m u w) :
    (m : ℝ) * ⟪u,w⟫ ≤ ‖u‖ * ‖w‖ := by
  obtain ⟨C,a,b,iso,U,W⟩ := leg
  let X : PiLp 2 (fun _ : Fin m => H) := WithLp.toLp 2 a
  let Y : PiLp 2 (fun _ : Fin m => H) := WithLp.toLp 2 b
  have diagN (i j : Fin m) (q : H) : ‖if i = j then q else 0‖^2 =
      if i = j then ‖q‖^2 else 0 := by split <;> simp
  have diagI (i j k : Fin m) : ⟪if i = j then a k else 0, if i = k then b j else 0⟫ =
      if i = k then (if i = j then ⟪a k,b j⟫ else 0) else 0 := by
    split_ifs <;> simp
  have aa : ‖u‖^2 = (m:ℝ) * ‖X‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,iso u u,PiLp.inner_apply]
    simp [U,X,diagN,sum_ite_irrel]
  have bb : ‖w‖^2 = (m:ℝ) * ‖Y‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,iso w w,PiLp.inner_apply]
    simp [W,Y,diagN]
  have ab : ⟪u,w⟫ = ⟪X,Y⟫ := by
    rw [iso u w,PiLp.inner_apply]
    simp [U,W,X,Y,diagI]
  have eq : (m:ℝ) * (‖X‖ * ‖Y‖) = ‖u‖ * ‖w‖ := by
    have sq : ((m:ℝ) * (‖X‖ * ‖Y‖))^2 = (‖u‖ * ‖w‖)^2 := by
      rw [mul_pow,mul_pow,mul_pow,aa,bb]
      ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp sq
  rw [ab,← eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (le_abs_self _)
  simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) X Y

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

/-- For each square, the designated assignments must pass on *one* input.
Each two competing successful outputs use a common leg with at least four
levels. No cardinality or numerical cross-overlap bound is postulated. -/
def BellDelivery (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ x z : V, x ≠ z → ∀ b ∈ diag G x z, ∀ a ∈ diag G x z, a ≠ b →
    ∃ (P : Finset (V × V)) (v : E) (u : V × V → E),
      (∀ i ∈ P, ‖u i‖^2 ≤ ⟪v,u i⟫) ∧
      (∀ i ∈ P, ‖v‖^2 < 2 * ‖u i‖^2) ∧
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∃ m ≥ 4, SharedLeg m (u i) (u j)) ∧
      (∀ j ∈ diag G x z, j ≠ b → j ≠ a → (j,j) ∈ P) ∧
      ((diag G x z).card = 2 → Contains G b a x z P)

theorem scored_of_bell (s : BellDelivery G H) : ScoredDelivery G H := by
  intro x z xz b hb a ha ab
  obtain ⟨P,v,u,proj,pass,legs,repeatPair,bypass⟩ := s x z xz b hb a ha ab
  refine ⟨P,v,u,⟨proj,pass,?_⟩,repeatPair,bypass⟩
  intro i hi j hj ne
  obtain ⟨m,hm,leg⟩ := legs i hi j hj ne
  have four : (4:ℝ) ≤ m := by exact_mod_cast hm
  by_cases neg : ⟪u i,u j⟫ < 0
  · exact neg.le.trans (by positivity)
  have c := mul_le_mul_of_nonneg_right four (le_of_not_gt neg)
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    (by rw [mul_comm]; exact c.trans (shared_leg_bound leg))

/-- Conditional global theorem from a shared-leg representation, strict
local scores and the D28 third-return rule. No graph dimension is assumed. -/
theorem cover_of_bell (s : BellDelivery G H) (t : A3 G) (hc : G.Connected)
    (big : 16 < Fintype.card V) : GridCover G :=
  cover_of_scores G (scored_of_bell G s) t hc big

end Turns

#print axioms Turns.shared_leg_bound
#print axioms Turns.cover_of_bell
