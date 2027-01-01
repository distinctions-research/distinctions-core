module

public import Distinctions.TwoDeletions.LowRank

@[expose] public section

/-!
# Unconditional bounds for arbitrary ranks

Fix an edge e and count the other edges in the fans through Wₑ. In a fan
of size m, each witness must spend m−1 points on the other endpoints.
A fan can therefore contribute at most m(d+2−m) points, including one
possible exterior endpoint per edge. This excludes small Wₑ from any
counterexample to the claimed geometric upper bound.
-/

namespace Distinctions.TwoDeletions
open Finset

namespace Pairs
variable {I V : Type} [Fintype I] [DecidableEq V] [DecidableEq I] (P : Pairs I V)

theorem exterior_le_edges (e : I) :
    (P.exterior e).card ≤ (univ.erase e).card := by
  have h : P.exterior e ⊆ (univ.erase e).biUnion (fun i => P.B i \ P.W e) := by
    intro t ht
    obtain ⟨i,x,hx,hi⟩ := P.attached ht
    have hb : t ∈ P.B i := by simp [hi]
    obtain ⟨_,hW,hB⟩ := P.exterior_spec.mp ht
    exact mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨fun he => hB (he ▸ hb),mem_univ _⟩,
      mem_sdiff.mpr ⟨hb,hW⟩⟩
  refine (card_le_card h).trans ?_
  conv_rhs => rw [← Nat.mul_one (univ.erase e).card]
  apply card_biUnion_le_card_mul
  intro i hi
  obtain ⟨x,hx,hb⟩ := P.hit e i (mem_erase.mp hi).1.symm
  have hsub : P.B i \ P.W e ⊆ (P.B i).erase x := by
    intro y hy
    exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp hy).2 (he.symm ▸ hx),(mem_sdiff.mp hy).1⟩
  exact (card_le_card hsub).trans (by rw [card_erase_of_mem hb,P.two])

private theorem fan_cost {d : ℕ} (hr : ∀ i, (P.A i).card ≤ d) (C : Finset I) (x : V) :
    4 * (∑ i ∈ P.fan C x, ((P.outside i).card + 1)) ≤ (d+2)^2 := by
  let m := (P.fan C x).card
  rcases (P.fan C x).eq_empty_or_nonempty with h|⟨j,hj⟩
  · simp [h]
  have hm : m ≤ d+2 := by
    have := P.fan_bound (mem_filter.mp hj).2 C
    have := P.w_le hr j
    unfold m
    omega
  have h := sum_le_card_nsmul (P.fan C x) (fun i => (P.outside i).card + 1) (d+2-m) (by
    intro i hi
    have := P.fan_bound (mem_filter.mp hi).2 C
    have := P.split i
    have := hr i
    unfold m
    change (P.outside i).card + 1 ≤ _
    omega)
  rw [smul_eq_mul] at h
  apply (Nat.mul_le_mul_left 4 h).trans
  change 4 * (m * (d+2-m)) ≤ (d+2)^2
  have he : d + 2 - m + m = d+2 := Nat.sub_add_cancel hm
  have hsq : (d+2-m + m)^2 = (d+2)^2 := congrArg (fun n : ℕ => n^2) he
  rcases le_total m (d+2-m) with hle|hle <;>
    nlinarith only [hsq, Nat.mul_le_mul_left m hle,Nat.mul_le_mul_left (d+2-m) hle]

theorem cover (e : I) (f : I → ℕ) :
    (∑ i ∈ univ.erase e, f i) ≤ ∑ x ∈ P.W e, ∑ i ∈ P.fan (univ.erase e) x, f i := by
  simp only [fan,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  obtain ⟨x,hx,hb⟩ := P.hit e i (mem_erase.mp hi).1.symm
  have h := single_le_sum (f := fun y => if y ∈ P.B i then f i else 0)
    (fun _ _ => Nat.zero_le _) hx
  simpa only [ite_eq_left hb] using h

/-- An explicit estimate valid at every edge, with no input from Bai. -/
theorem fan_estimate {d : ℕ} (hr : ∀ i, (P.A i).card ≤ d) (e : I) :
    4 * P.size ≤ 4 * (d+2) + (P.W e).card * (d+2)^2 := by
  let f : I → ℕ := fun i => (P.outside i).card + 1
  have h := Nat.mul_le_mul_left 4 (P.cover e f)
  conv_rhs at h => rw [Finset.mul_sum]
  have hu := sum_le_card_nsmul (P.W e) (fun x => 4 * ∑ i ∈ P.fan (univ.erase e) x, f i)
    ((d+2)^2) (fun x _ => P.fan_cost hr _ x)
  rw [smul_eq_mul] at hu
  have hl := h.trans hu
  unfold f at hl
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_one] at hl
  have hs := P.size_le
  rw [← sum_erase_add _ _ (mem_univ e),P.U_size e] at hs
  have := P.exterior_le_edges e
  have := P.split e
  have := hr e
  omega

end Pairs
end Distinctions.TwoDeletions
