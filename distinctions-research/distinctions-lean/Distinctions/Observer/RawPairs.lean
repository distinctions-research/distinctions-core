module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Swapping one missed connection and counting routes

Each job shares the same background and changes a single miss to a hit.
A crossed connection replaces a different miss with an orthogonal copy.
All moving outputs go through one contraction. Only the normal jobs owe
a minimum average movement probability.
-/

noncomputable section
namespace Distinctions.Observer.RawPairs

open Finset
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*}

structure Leads (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  hit : E
  miss : E
  swap : E
  lengths : ‖miss‖ ^ 2 = ‖hit‖ ^ 2
  crossed : ‖swap‖ ^ 2 = ‖hit‖ ^ 2
  flip : ⟪miss, swap⟫ = 0
  flag : ⟪hit, miss⟫ = 0
  other : ⟪hit, swap⟫ = 0

def short (l : Leads E) : E := l.hit - (1/2 : ℝ) • (l.miss + l.swap)

theorem short_sq (l : Leads E) : ‖short l‖ ^ 2 = 3/2 * ‖l.hit‖ ^ 2 := by
  rw [short, norm_sub_sq_real, real_inner_smul_right, inner_add_right,
    l.flag, l.other, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2),
    mul_pow, norm_add_sq_real, l.flip, l.lengths, l.crossed]
  ring

/-- K collects all moving components. The incumbent is left out. -/
structure Reader (l : ι → Leads E) (K : E →ₗ[ℝ] F) (z : ι → E) : Prop where
  contract : ∀ v, ‖K v‖ ≤ ‖v‖
  background : ∃ b : E, ∀ i, z i = b + ((l i).hit - (l i).miss)
  safe : ∃ slot : ι → Submodule ℝ F,
    (∀ i j, i ≠ j → ∀ x ∈ slot i, ∀ y ∈ slot j, ⟪x, y⟫ = 0) ∧
    (∀ i, K (z i) ∈ slot i) ∧
    ∀ i j, i ≠ j → K (z i - ((l j).miss - (l j).swap)) ∈ slot i

variable [Fintype ι] {l : ι → Leads E} {K : E →ₗ[ℝ] F} {z : ι → E}

/-- Two different jobs miss the same route. The change to their movement
must lie in both output slots, so it vanishes. -/
theorem killed (hp : 3 ≤ Fintype.card ι) (h : Reader l K z) (r : ι) :
    K (l r).miss = K (l r).swap := by
  classical
  have hc : 1 < (univ.erase r).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hc
  obtain ⟨slot, separate, normal, cross⟩ := h.safe
  have hm (t : ι) (ht : t ∈ univ.erase r) : K (l r).miss - K (l r).swap ∈ slot t := by
    have hx := cross t r (mem_erase.mp ht).1
    rw [map_sub, map_sub] at hx
    simpa using (slot t).sub_mem (normal t) hx
  have hv := separate i j hij _ (hm i hi) _ (hm j hj)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hv)

theorem compressed (hp : 3 ≤ Fintype.card ι) (h : Reader l K z) :
    ∃ b : E, ∀ i, K (z i) = K (b + short (l i)) := by
  obtain ⟨b, hb⟩ := h.background
  refine ⟨b, fun i => ?_⟩
  rw [hb, short, map_add, map_add, map_sub, map_sub, map_smul, map_add, ← killed hp h i,
    ← two_smul ℝ, smul_smul, show (1/2:ℝ)*2 = 1 by norm_num, one_smul]

theorem movement (hp : 3 ≤ Fintype.card ι) (h : Reader l K z)
    {i j : ι} (hij : i ≠ j) (ho : ⟪short (l i), short (l j)⟫ = 0) :
    ‖K (z i)‖ ^ 2 + ‖K (z j)‖ ^ 2 ≤ 3/2 * (‖(l i).hit‖ ^ 2 + ‖(l j).hit‖ ^ 2) := by
  obtain ⟨b, hb⟩ := compressed hp h
  obtain ⟨slot, sep, hn, _⟩ := h.safe
  have he : K (short (l i) - short (l j)) = K (z i) - K (z j) := by
    rw [hb, hb, ← map_sub, add_sub_add_left_eq_sub]
  have hx := pow_le_pow_left₀ (norm_nonneg _) (h.contract (short (l i) - short (l j))) 2
  rw [he, norm_sub_sq_real, sep i j hij _ (hn i) _ (hn j), norm_sub_sq_real, ho,
    short_sq, short_sq] at hx
  linarith

variable {w : ι → ℝ} {δ : ℝ}

/-- Sum the pair constraints through one fixed route. -/
theorem row (h : ∀ i j, i ≠ j → 1-δ ≤ 3/2 * (w i + w j)) (i : ι) :
    ((Fintype.card ι : ℝ)-1) * (1-δ) ≤
      3/2 * (((Fintype.card ι : ℝ)-2)*w i + ∑ j, w j) := by
  classical
  have a := sum_le_sum (s := univ.erase i) (fun j hj => h i j (mem_erase.mp hj).1.symm)
  rw [sum_const, ← mul_sum, sum_add_distrib, sum_const,
    card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one,
    sum_erase_eq_sub (mem_univ i)] at a
  linarith

theorem count (hp : 3 ≤ Fintype.card ι) (hw : ∑ i, w i ≤ 1)
    (h : ∀ i j, i ≠ j → 1-δ ≤ 3/2 * (w i + w j)) :
    (Fintype.card ι : ℝ) * (1-δ) ≤ 3 := by
  have ha := sum_le_sum (s := univ) (fun i _ => row h i)
  rw [sum_const, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul] at ha
  have hc : 3 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hp
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 3) |>.trans_eq
    (mul_one _))
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card ι : ℝ)-1 by linarith)
  linarith

theorem three (hp : 3 ≤ Fintype.card ι) (hw : ∑ i, w i ≤ 1)
    (h : ∀ i j, i ≠ j → 1-δ ≤ 3/2 * (w i + w j)) (hd : δ < 1/4) :
    Fintype.card ι = 3 := by
  have hi := count hp hw h
  by_contra hn
  have hc : 4 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast (show 4 ≤ Fintype.card ι by omega)
  nlinarith

theorem equal_thirds (hp : 3 ≤ Fintype.card ι) (hw : ∑ i, w i ≤ 1)
    (h : ∀ i j, i ≠ j → 1-0 ≤ 3/2 * (w i + w j)) :
    Fintype.card ι = 3 ∧ (∑ i, w i) = 1 ∧ ∀ i, w i = 1/3 := by
  have hc := three hp hw h (by norm_num)
  have hl (i : ι) : 1/3 ≤ w i := by
    have hr := row h i
    rw [hc] at hr
    norm_num at hr
    linarith
  have hs : (∑ _i : ι, (1/3 : ℝ)) = 1 := by norm_num [hc]
  have ht : (∑ i, w i) = 1 := le_antisymm hw (hs ▸ sum_le_sum (s := univ) (fun i _ => hl i))
  refine ⟨hc, ht, fun i => ?_⟩
  apply le_antisymm _ (hl i)
  by_contra! hi
  have hh := sum_lt_sum (s := univ) (fun j _ => hl j) ⟨i, mem_univ i, hi⟩
  linarith

end Distinctions.Observer.RawPairs
