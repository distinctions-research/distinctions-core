module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Group
public import Distinctions.Core.FiniteProbInfo

@[expose] public section

/-!
# Finite group averages and inventories (The Physics of a Record, §§4–5)

Representations are real linear maps. Complex representations can be read
over the underlying real space. The algebraic part needs no isometry premise.
-/

noncomputable section
namespace Distinctions.FiniteGroupAvg
open Finset FiniteProbInfo

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (R : G →* Module.End ℝ E)

section Average
variable (K : Subgroup G) [Fintype K]

def average : Module.End ℝ E :=
  (Fintype.card K : ℝ)⁻¹ • ∑ k : K, R k.val

theorem apply_average (v : E) :
    average R K v = (Fintype.card K : ℝ)⁻¹ • ∑ k : K, R k.val v := by
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply]

theorem fixed (v : E) (h : K) : R h.val (average R K v) = average R K v := by
  rw [apply_average, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun k => ?_
  change R h.val (R k.val v) = R (h.val * k.val) v
  rw [map_mul, Module.End.mul_apply]

theorem fixed_iff (v : E) :
    average R K v = v ↔ ∀ h : K, R h.val v = v := by
  constructor
  · intro hv h
    exact (congrArg (R h.val) hv.symm).trans ((fixed R K v h).trans hv)
  intro hv
  rw [apply_average]
  simp only [hv, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast Fintype.card_ne_zero

theorem idempotent (v : E) : average R K (average R K v) = average R K v :=
  (fixed_iff R K _).mpr (fixed R K v)

theorem commutes [K.Normal] (g : G) (v : E) :
    R g (average R K v) = average R K (R g v) := by
  rw [apply_average, apply_average, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (MulAut.conjNormal (H := K) g).toEquiv _ _ fun k => ?_
  change R g (R k.val v) = R ((MulAut.conjNormal g k).val) (R g v)
  rw [MulAut.conjNormal_apply, ← Module.End.mul_apply, ← map_mul,
    ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

theorem kill_remainder (v : E) : average R K (v - average R K v) = 0 := by
  rw [map_sub, idempotent, sub_self]

end Average

variable [Fintype (commutator G)]

/-- Swapping adjacent events cannot change the action on the projected space. -/
theorem swap_projected (x y : G) (v : E) :
    R (y*x) (average R (commutator G) v) = R (x*y) (average R (commutator G) v) := by
  have hk : ⁅y,x⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have he : y*x = ⁅y,x⁆ * (x*y) := by rw [commutatorElement_def]; group
  rw [he, map_mul, Module.End.mul_apply, commutes R (commutator G) (x*y),
      fixed R (commutator G) _ ⟨_, hk⟩]

/-- Equal inventories have exactly the same projected product, even before
taking a conditional expectation. -/
theorem inventory {l r : List G} (h : l.Perm r) (v : E) :
    R l.prod (average R (commutator G) v) = R r.prod (average R (commutator G) v) := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.prod_cons, map_mul, Module.End.mul_apply, ih]
  | swap x y l =>
    rw [List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons,
      ← mul_assoc, ← mul_assoc, map_mul, map_mul R (x*y), Module.End.mul_apply,
      Module.End.mul_apply, commutes R (commutator G) l.prod, swap_projected]
  | trans _ _ ih ih' => exact ih.trans ih'


/-! ## Finite block witnesses

Each k in the commutator subgroup has two words with equal counts
and products k and 1. This gives a quantitative alternative to the
unit-sphere compactness argument. The generating list need only realize
all elements by positive words. -/

section Words
variable {A : Type*} (letter : A → G)

def product (w : List A) : G := (w.map letter).prod

omit [Fintype (commutator G)] in
@[simp] theorem product_append (l r : List A) :
    product letter (l ++ r) = product letter l * product letter r := by simp [product]

def Generates : Prop := ∀ g, ∃ w, product letter w = g

omit [Fintype (commutator G)] in
theorem permuted_words (gen : Generates letter) (k : G) (hk : k ∈ commutator G) :
    ∃ l r, l.Perm r ∧ product letter l = k ∧ product letter r = 1 := by
  rw [commutator_eq_closure] at hk
  induction hk using Subgroup.closure_induction with
  | one => exact ⟨[], [], .refl _, rfl, rfl⟩
  | mem g h =>
    obtain ⟨x, y, rfl⟩ := h
    obtain ⟨u, hu⟩ := gen x
    obtain ⟨v, hv⟩ := gen y
    obtain ⟨t, ht⟩ := gen (x⁻¹*y⁻¹)
    refine ⟨(u ++ v) ++ t, (v ++ u) ++ t,
      List.perm_append_comm.append (.refl _), ?_, ?_⟩ <;>
      simp only [product_append, hu, hv, ht, commutatorElement_def] <;> group
  | mul x y _ _ ih jh =>
    obtain ⟨u, v, h, hu, hv⟩ := ih
    obtain ⟨w, z, h', hw, hz⟩ := jh
    exact ⟨u ++ w, v ++ z, h.append h', by simp [hu, hw], by simp [hv, hz]⟩
  | inv x _ ih =>
    obtain ⟨u, v, h, hu, hv⟩ := ih
    obtain ⟨t, ht⟩ := gen x⁻¹
    exact ⟨v ++ t, u ++ t, h.symm.append (.refl _), by simp [hv, ht], by simp [hu, ht]⟩

/-- A single positive block length works for every k. Common left padding
keeps the relative product unchanged. -/
theorem common_length (gen : Generates letter) (filler : A) :
    ∃ B : ℕ, 0 < B ∧ ∀ k : commutator G, ∃ l r : List A,
      l.length = B ∧ r.length = B ∧ l.Perm r ∧
      product letter l = product letter r * k.val := by
  choose u v h using fun k : commutator G => permuted_words letter gen k.val k.property
  let B := univ.sup (fun k => (u k).length) + 1
  refine ⟨B, Nat.succ_pos _, fun k => ?_⟩
  have hle : (u k).length ≤ B := Nat.le_succ_of_le
    (le_sup (f := fun k => (u k).length) (mem_univ k))
  let t := List.replicate (B-(u k).length) filler
  have hp := (h k).1.append_left t
  have ht : (t ++ u k).length = B := by simp [t, Nat.sub_add_cancel hle]
  exact ⟨_, _, ht, hp.length_eq.symm.trans ht, hp, by simp [(h k).2.1, (h k).2.2]⟩

end Words
end Distinctions.FiniteGroupAvg

namespace Distinctions.FiniteGroupAvg

/-- Restriction along H ≤ K enlarges the commutant. In particular take
H to be the commutator subgroup and K to be the whole group. -/
theorem commutant_mono {G E : Type*} [Group G] [AddCommGroup E] [Module ℝ E]
    (R : G →* Module.End ℝ E) {H K : Subgroup G} (h : H ≤ K) (T : Module.End ℝ E)
    (hc : ∀ k : K, Commute T (R k.val)) :
    ∀ k : H, Commute T (R k.val) := fun k => hc ⟨k.val, h k.property⟩

open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : G →* Module.End ℝ E) (K : Subgroup G) [Fintype K]

/-- The residual after averaging is orthogonal to every invariant vector. -/
theorem orthogonal (iso : ∀ g x y, ⟪R g x, R g y⟫ = ⟪x, y⟫) (v w : E)
    (hw : ∀ h : K, R h.val w = w) : ⟪v - average R K v, w⟫ = 0 := by
  have he (h : K) : ⟪R h.val v, w⟫ = ⟪v, w⟫ := by
    simpa only [hw h] using iso h.val v w
  have hn : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [inner_sub_left, apply_average, real_inner_smul_left, sum_inner]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn, sub_self]

end Distinctions.FiniteGroupAvg
