module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Waiting for a word in a uniformly filled register

A window fixes letters at w distinct places of a uniformly distributed
string. Overlapping windows may be dependent. If every overlapping pair
forces different letters somewhere, its covariance is nonpositive.
Counting strings directly gives the early and late failure bounds without
any independence assumption on successive tests.
-/

namespace Distinctions.Observer.ServiceGate.Window
open Finset

variable {Ω J : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype J] [DecidableEq J]

/-- A second moment estimate with denominators cleared. R is the reciprocal
of the common hit probability. -/
theorem miss_bound (A : J → Finset Ω) (R : ℕ)
    (one : ∀ i, R * (A i).card = Fintype.card Ω)
    (pair : ∀ i j, i ≠ j → R^2 * (A i ∩ A j).card ≤ Fintype.card Ω) :
    (univ \ univ.biUnion A).card * Fintype.card J ≤ Fintype.card Ω * R := by
  by_cases emp : Fintype.card J = 0
  · simp [emp]
  let H (i : J) (x : Ω) : ℝ := if x ∈ A i then R else 0
  have eh (i : J) : ∑ x, H i x = (Fintype.card Ω : ℝ) := by
    simp [H, ← sum_filter, mul_comm, ← one i]
  have ehh (i j : J) : ∑ x, H i x * H j x =
      (R : ℝ)^2 * (A i ∩ A j).card := by
    have aux (x : Ω) : H i x * H j x =
        if x ∈ A i ∩ A j then (R : ℝ)^2 else 0 := by
      by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [hi,hj,H,sq]
    simp only [aux, ← sum_filter]
    rw [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  let Y (i : J) (x : Ω) := H i x - 1
  have cov (i j : J) : ∑ x, Y i x * Y j x ≤
      if j = i then (Fintype.card Ω : ℝ) * R else 0 := by
    simp only [Y,sub_mul,mul_sub,one_mul,mul_one,sum_sub_distrib,eh,ehh,
      sum_const,card_univ,nsmul_eq_mul]
    split
    · subst j
      rw [inter_self]
      have h : (R : ℝ) * (A i).card = Fintype.card Ω := by exact_mod_cast one i
      nlinarith [congrArg (fun z : ℝ => z * R) h]
    · rename_i h
      have hp : (R : ℝ)^2 * (A i ∩ A j).card ≤ Fintype.card Ω := by
        exact_mod_cast pair i j (Ne.symm h)
      linarith
  let M := univ \ univ.biUnion A
  have variance : (M.card : ℝ) * (Fintype.card J : ℝ)^2 ≤
      (Fintype.card J : ℝ) * (Fintype.card Ω * (R : ℝ)) := by
    calc
      _ = ∑ x ∈ M, (∑ i, Y i x)^2 := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro x hx
        have hz (i : J) : x ∉ A i := fun h =>
          (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
        simp [Y,H,hz]
      _ ≤ ∑ x, (∑ i, Y i x)^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ M) (fun _ _ _ => sq_nonneg _)
      _ = ∑ i, ∑ j, ∑ x, Y i x * Y j x := by
        simp only [sq,sum_mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        exact sum_comm
      _ ≤ ∑ i : J, ∑ j : J, if j = i then (Fintype.card Ω : ℝ) * R else 0 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => cov i j
      _ = _ := by simp
  have pos : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero emp
  have h : (M.card : ℝ) * Fintype.card J ≤ (Fintype.card Ω : ℝ) * R := by
    apply le_of_mul_le_mul_left _ pos
    linarith
  exact_mod_cast h

variable {L I : Type*} [Fintype L] [DecidableEq L] [Fintype I]

/-- Assign letters only at the marked positions. -/
def cylinder (s : Finset L) (f : L → I) : Finset (L → I) :=
  Fintype.piFinset fun i => if i ∈ s then {f i} else univ

theorem mem_cylinder {s : Finset L} {f x : L → I} :
    x ∈ cylinder s f ↔ ∀ i ∈ s, x i = f i := by
  rw [cylinder, Fintype.mem_piFinset]
  refine ⟨fun h i hi => ?_,fun h i => ?_⟩
  · simpa [hi] using h i
  · by_cases hi : i ∈ s
    · simp [hi,h i hi]
    · simp [hi]

theorem cylinder_card (s : Finset L) (f : L → I) :
    (Fintype.card I)^s.card * (cylinder s f).card = Fintype.card (L → I) := by
  have eq : (Fintype.card I)^s.card = ∏ i : L, if i ∈ s then Fintype.card I else 1 := by
    simp [← prod_filter]
  rw [eq,cylinder,Fintype.card_piFinset,← prod_mul_distrib,Fintype.card_fun,
    ← card_univ (α := L), ← prod_const]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [hi]

variable [DecidableEq I]

theorem cylinder_pair (s t : Finset L) (f g : L → I)
    (h : Disjoint s t ∨ ∃ i ∈ s ∩ t, f i ≠ g i) :
    (Fintype.card I)^(s.card + t.card) * (cylinder s f ∩ cylinder t g).card ≤
      Fintype.card (L → I) := by
  rcases h with hd | ⟨i,hi,hne⟩
  · let k (i : L) := if i ∈ s then f i else g i
    have sub : cylinder s f ∩ cylinder t g ⊆ cylinder (s ∪ t) k := by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_inter.mp hx
      apply mem_cylinder.mpr
      intro i hi
      by_cases hs : i ∈ s
      · simpa [k,hs] using mem_cylinder.mp ha i hs
      · simpa [k,hs] using mem_cylinder.mp hb i ((mem_union.mp hi).resolve_left hs)
    rw [← card_union_of_disjoint hd]
    exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans_eq (cylinder_card _ _)
  · have empty : cylinder s f ∩ cylinder t g = ∅ := by
      ext x
      simp only [mem_inter, not_mem_empty, iff_false]
      rintro ⟨ha,hb⟩
      obtain ⟨hs,ht⟩ := mem_inter.mp hi
      exact hne ((mem_cylinder.mp ha i hs).symm.trans (mem_cylinder.mp hb i ht))
    simp [empty]

omit [DecidableEq J] in
theorem early (s : J → Finset L) (f : J → L → I) {w : ℕ} (size : ∀ i, (s i).card = w) :
    (Fintype.card I)^w * (univ.biUnion fun i => cylinder (s i) (f i)).card ≤
      Fintype.card J * Fintype.card (L → I) := by
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans_eq ?_
  rw [mul_sum]
  simp_rw [show ∀ i, (Fintype.card I)^w * (cylinder (s i) (f i)).card =
    Fintype.card (L → I) from fun i => by rw [← size i,cylinder_card]]
  simp

theorem late (s : J → Finset L) (f : J → L → I) {w : ℕ} (size : ∀ i, (s i).card = w)
    (separate : ∀ i j, i ≠ j → Disjoint (s i) (s j) ∨
      ∃ k ∈ s i ∩ s j, f i k ≠ f j k) :
    (univ \ univ.biUnion fun i => cylinder (s i) (f i)).card * Fintype.card J ≤
      Fintype.card (L → I) * (Fintype.card I)^w := by
  apply miss_bound
  · intro i
    rw [← size i,cylinder_card]
  · intro i j hij
    have h := cylinder_pair _ _ _ _ (separate i j hij)
    rwa [size,size,pow_add,← sq] at h

section Scan
variable {N w : ℕ} (pos : Fin (N+w) ↪ L)

def slots (i : Fin N) : Finset L :=
  univ.image fun p : Fin w => pos ⟨i.val + p.val, by omega⟩

def letters (a b : I) (i : Fin N) (k : L) : I :=
  if k = pos ⟨i.val, by omega⟩ then a else b

omit [Fintype L] in
theorem slots_card (i : Fin N) : (slots pos i).card = w := by
  unfold slots
  rw [card_image_of_injective]
  · simp
  · intro p q h
    have eq := congrArg Fin.val (pos.injective h)
    exact Fin.ext (Nat.add_left_cancel eq)

omit [Fintype L] [Fintype I] [DecidableEq I] in
theorem overlap {a b : I} (ab : a ≠ b) {i j : Fin N} (lt : i < j)
    (h : ¬ Disjoint (slots pos i) (slots pos j)) :
    ∃ k ∈ slots pos i ∩ slots pos j, letters pos a b i k ≠ letters pos a b j k := by
  obtain ⟨x,hi,hj⟩ := not_disjoint_iff.mp h
  obtain ⟨p,_,hp⟩ := mem_image.mp hi
  obtain ⟨q,_,hq⟩ := mem_image.mp hj
  have eq : i.val + p.val = j.val + q.val :=
    congrArg Fin.val (pos.injective (hp.trans hq.symm))
  let start (r : Fin N) : Fin (N+w) := ⟨r.val, by omega⟩
  refine ⟨pos (start j),mem_inter.mpr ⟨?_,?_⟩,?_⟩
  · refine mem_image.mpr ⟨⟨j.val-i.val,by omega⟩,mem_univ _,?_⟩
    apply congrArg pos
    apply Fin.ext
    simp only [start]
    omega
  · refine mem_image.mpr ⟨⟨0,by omega⟩,mem_univ _,?_⟩
    simp [start]
  · have ne : pos (start j) ≠ pos (start i) :=
      fun e => (ne_of_gt lt) (Fin.ext (congrArg (@Fin.val (N+w)) (pos.injective e)))
    change (if pos (start j) = pos (start i) then a else b) ≠
      (if pos (start j) = pos (start j) then a else b)
    simp [ne,ab.symm]

/-- Among N consecutive windows in a uniformly filled stretch, the fraction
containing the word anywhere is at most N / d^w. The fraction missing it
entirely is at most d^w / N. Both inequalities also cover empty samples. -/
theorem scan {a b : I} (ab : a ≠ b) :
    let hit := univ.biUnion fun i : Fin N => cylinder (slots pos i) (letters pos a b i)
    (Fintype.card I)^w * hit.card ≤ N * Fintype.card (L → I) ∧
    (univ \ hit).card * N ≤ Fintype.card (L → I) * (Fintype.card I)^w := by
  have sep : ∀ i j : Fin N, i ≠ j → Disjoint (slots pos i) (slots pos j) ∨
      ∃ k ∈ slots pos i ∩ slots pos j, letters pos a b i k ≠ letters pos a b j k := by
    intro i j hij
    by_cases hd : Disjoint (slots pos i) (slots pos j)
    · exact Or.inl hd
    right
    rcases lt_or_gt_of_ne hij with lt|gt
    · exact overlap pos ab lt hd
    · obtain ⟨k,hk,ne⟩ := overlap pos ab gt (fun h => hd h.symm)
      rw [inter_comm] at hk
      exact ⟨k,hk,ne.symm⟩
  constructor
  · simpa only [Fintype.card_fin] using early _ (letters pos a b) (slots_card pos)
  · simpa only [Fintype.card_fin] using late _ _ (slots_card pos) sep

end Scan
end Distinctions.Observer.ServiceGate.Window
