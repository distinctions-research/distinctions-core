module

public import Distinctions.TwoDeletions.SmallDimensions

@[expose] public section

/-!
# A universal cubic upper bound without the residual estimate

Each fan has m edges. If s is the smallest graph witness, the
deficit on each of these edges is at most d+1−max(m,s). Thus the
total deficit on the s covering fans is at most 4(d+1)³/27.
Counting exterior sites separately costs at most (d+1)²/4.
-/

namespace Distinctions.TwoDeletions
open Finset

def cubic (d : ℕ) : ℕ := d+2 + (d+1)^2/4 + (4*(d+1)^3)/27

namespace Pairs
variable {I V : Type} [Fintype I] [DecidableEq V] [DecidableEq I] (P : Pairs I V)

private theorem cubic_arithmetic {x y : ℕ} (h : x ≤ y) :
    27 * x^2 * (y-x) ≤ 4 * y^3 := by
  have hs : 27 * (x:ℤ)^2 * ((y:ℤ)-x) ≤ 4 * (y:ℤ)^3 := by
    have hnonneg : 0 ≤ (y:ℤ) + 3*x := by omega
    nlinarith only [mul_nonneg (sq_nonneg (2*(y:ℤ)-3*x)) hnonneg]
  rw [← Nat.cast_sub h] at hs
  exact_mod_cast hs

private theorem fan_deficit {d s : ℕ} (hr : ∀ i, (P.A i).card ≤ d)
    (hmin : ∀ i, s ≤ (P.W i).card) (hs : 0 < s) (C : Finset I) (x : V) :
    27 * (∑ i ∈ P.fan C x, (P.outside i).card) ≤ 4*(d+1)^3/s := by
  let m := (P.fan C x).card
  let b := max m s
  rcases (P.fan C x).eq_empty_or_nonempty with h|⟨j,hj⟩
  · simp [h]
  have hb : b ≤ d+1 := by
    have := P.fan_bound (mem_filter.mp hj).2 C
    have := P.w_le hr j
    have := hmin j
    unfold b m
    omega
  have h := sum_le_card_nsmul (P.fan C x) (fun i => (P.outside i).card) (d+1-b) (by
    intro i hi
    change (P.outside i).card ≤ _
    have := P.fan_bound (mem_filter.mp hi).2 C
    have := P.split i
    have := hr i
    have := hmin i
    unfold b m
    omega)
  rw [smul_eq_mul] at h
  apply (Nat.le_div_iff_mul_le hs).mpr
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 27 h) (show s ≤ b from le_max_right _ _)).trans
  apply le_trans _ (cubic_arithmetic hb)
  change 27 * (m*(d+1-b)) * b ≤ _
  have hmb : m ≤ b := le_max_left _ _
  have hle := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 27
    (Nat.mul_le_mul_right (d+1-b) hmb))
  exact hle.trans (le_of_eq (by ring))

theorem cubic_bound {d : ℕ} (hr : ∀ i, (P.A i).card ≤ d) : P.size ≤ cubic d := by
  rcases (univ : Finset I).eq_empty_or_nonempty with h|h
  · simp [size,h]
  obtain ⟨e,_,he⟩ := exists_min_image univ (fun i => (P.W i).card) h
  let s := (P.W e).card
  have hmin : ∀ i, s ≤ (P.W i).card := fun i => he i (mem_univ _)
  unfold cubic
  by_cases hs : 0 < s
  · have hcov := Nat.mul_le_mul_left 27 (P.cover e (fun i => (P.outside i).card))
    conv_rhs at hcov => rw [Finset.mul_sum]
    have hu := sum_le_card_nsmul (P.W e)
      (fun x => 27 * ∑ i ∈ P.fan (univ.erase e) x, (P.outside i).card)
      (4*(d+1)^3/s) (fun x _ => P.fan_deficit hr hmin hs _ x)
    rw [smul_eq_mul] at hu
    have hl := hcov.trans (hu.trans (Nat.mul_div_le _ s))
    have hsize := P.size_le
    rw [← sum_erase_add _ _ (mem_univ e),P.U_size e] at hsize
    have := P.exterior_le (P.w_le hr) e
    have := P.split e
    have := hr e
    omega
  · have h0 : (P.W e).card = 0 := by change s = 0; omega
    have hle := P.fan_estimate hr e
    rw [h0,Nat.zero_mul] at hle
    omega

end Pairs

theorem critical_cubic {d n : ℕ} (hn : n ∈ criticalSizes d 3) : n ≤ cubic d := by
  obtain ⟨V,dec,H,hc,hr,rfl⟩ := hn
  obtain ⟨P,hA,he⟩ := hc.pairs
  rw [← he]
  exact P.cubic_bound (fun i => by rw [hA]; exact hr _ i.property)

def uniform (d : ℕ) := max ((d+1)*3) (cubic d)

theorem hull_uniform {d n : ℕ} (hn : n ∈ hullSizes d 2) : n ≤ uniform d := by
  rw [hullSizes_eq] at hn
  rcases reduction hn with hs|hc
  · exact le_max_of_le_left hs
  · exact le_max_of_le_right (critical_cubic hc)

/-- A completely unconditional size bound, in every dimension. -/
theorem certificate_uniform (d : ℕ) : uniform d ∈ certificates d 2 := by
  intro I V fi fv dv X hd hc
  obtain ⟨s,hs,hsize⟩ := prune hc
  rw [hd, ← hullSizes_eq] at hsize
  exact ⟨s,hull_uniform hsize,hs⟩

/-- The value of the original geometric problem is bracketed without
assuming any external hypergraph theorem. -/
theorem bracket {d : ℕ} (hd : 1 ≤ d) :
    (∀ n ∈ certificates d 2, bound d ≤ n) ∧ uniform d ∈ certificates d 2 := by
  refine ⟨fun _ hn => hull_le_certificate ?_ hn,certificate_uniform d⟩
  rw [hullSizes_eq]
  exact lower hd

end Distinctions.TwoDeletions
