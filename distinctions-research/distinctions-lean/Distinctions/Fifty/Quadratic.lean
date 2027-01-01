module

public import Distinctions.Fifty.Audit

@[expose] public section

/-!
# A change of instrument erases the price gap

On a 37-site table with full quadratic rank, every binary column is
realizable by a quadratic test. Check one singleton per site except the
last. The matching lower bound holds even with arbitrary Boolean tests.
-/

namespace Distinctions.Fifty
open Adaptive List

/-- At most one active site can go unqueried along the identity path. -/
theorem audit_lower {α β : Type*} {D : Finset α} {allowed : α → β → Prop}
    {read : β → α → Bool} {k : ℕ} (h : k ∈ Budgets D allowed read) : D.card ≤ k+1 := by
  classical
  obtain ⟨q,_,hq,hk⟩ := budget_iff_trace.mp h
  let seen := (q.map Prod.fst).toFinset
  have hs : seen.card ≤ k := (toFinset_card_le _).trans (by simpa using hk)
  have hmiss : (D \ seen).card ≤ 1 := by
    rcases (D \ seen).eq_empty_or_nonempty with he|hne
    · simp [he]
    obtain ⟨i,hi,hsep⟩ := hq.sink Finset.sdiff_subset hne
    have he : ∀ j ∈ D \ seen, j = i := by
      intro j hj
      apply Classical.byContradiction
      intro hji
      obtain ⟨t,ht,_⟩ := hsep j hj hji
      exact (Finset.mem_sdiff.mp hi).2 (mem_toFinset.mpr (mem_map.mpr ⟨(i,t),ht,rfl⟩))
    exact Finset.card_le_one.mpr (fun a ha b hb => (he a ha).trans (he b hb).symm)
  have := Finset.card_le_card_sdiff_add_card (s := D) (t := seen)
  omega

private theorem col_lt (s : List ℕ) (i : ℕ) : col s i < 2^s.length := by
  induction s with
  | nil => exact Nat.two_pow_pos _
  | cons a s ih =>
    rw [length_cons,Nat.pow_succ]
    change 2 * col s i + (a.testBit i).toNat < _
    have := (a.testBit i).toNat_le
    omega

private theorem quadratic_lt {s : List ℕ} (hs : s.length = 37)
    {v : ℕ} (hv : v ∈ quadratic s) : v < 2^37 := by
  unfold quadratic at hv
  rcases mem_append.mp hv with hv|hv
  · rcases mem_cons.mp hv with rfl|hv
    · decide
    · obtain ⟨i,_,rfl⟩ := mem_map.mp hv
      rw [← hs]
      exact col_lt _ _
  · obtain ⟨i,_,hi⟩ := mem_flatMap.mp hv
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    rw [← hs]
    exact Nat.and_lt_two_pow _ (col_lt _ _)

theorem masks_lt {columns : List ℕ} {v n : ℕ} (hs : ∀ x ∈ columns, x < 2^n)
    (hv : v ∈ masks columns) : v < 2^n := by
  induction columns generalizing v with
  | nil =>
    simp [masks] at hv
    exact hv ▸ Nat.two_pow_pos _
  | cons x t ih =>
    have ht : ∀ y ∈ t, y < 2^n := fun _ hy => hs _ (mem_cons_of_mem _ hy)
    rcases masks_cons.mp hv with hv|⟨y,hy,rfl⟩
    · exact ih ht hv
    · exact Nat.xor_lt_two_pow (ih ht hy) (hs _ (mem_cons_self ..))

/-- Full rank implies all possible columns by containment and cardinality.
The proof never enumerates the 2^37 vectors. -/
theorem quadratic_all {s : List ℕ} (hs : s.length = 37) (hr : Rank (quadratic s) 37) :
    ∀ x, x ∈ masks (quadratic s) ↔ x < 2^37 := by
  have he : (masks (quadratic s)).toFinset = Finset.range (2^37) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_range.mpr (masks_lt (fun _ h => quadratic_lt hs h)
        (mem_toFinset.mp hx))
    · rw [Finset.card_range]
      exact hr.ge
  intro x
  rw [← mem_toFinset,he,Finset.mem_range]

def quadraticBudgets (s : List ℕ) := auditBudgets (masks (quadratic s))

theorem quadratic_min {s : List ℕ} (hs : s.length = 37) (hr : Rank (quadratic s) 37) :
    IsLeast (quadraticBudgets s) 36 := by
  constructor
  · let q := (range 36).map (fun i => (i,(2:ℕ)^i))
    refine budget_iff_order.mpr ⟨q,range 37,?_,⟨nodup_range,?_,?_⟩,by simp [q]⟩
    · intro e he
      obtain ⟨i,hi,rfl⟩ := mem_map.mp he
      have h : i < 37 := (mem_range.mp hi).trans (by decide)
      exact ⟨Finset.mem_range.mpr h,(quadratic_all hs hr _).mpr
        (Nat.pow_lt_pow_right (by decide) h)⟩
    · ext i
      rw [mem_toFinset,mem_range,active,Finset.mem_range]
    · apply pairwise_lt_range.imp_of_mem
      intro i j _ hj hij
      have hi : i < 36 := by
        have := mem_range.mp hj
        omega
      refine ⟨2^i,mem_map.mpr ⟨i,mem_range.mpr hi,rfl⟩,?_⟩
      simp [Nat.testBit_two_pow,ne_of_lt hij]
  · intro k hk
    have h := audit_lower hk
    change (Finset.range 37).card ≤ k + 1 at h
    rw [Finset.card_range] at h
    omega

/-- Adaptive parity costs differ by one. Adaptive quadratic costs coincide. -/
theorem adaptive_prices :
    IsLeast (parityBudgets easy) 64 ∧ IsLeast (parityBudgets hard) 65 ∧
      IsLeast (quadraticBudgets easy) 36 ∧ IsLeast (quadraticBudgets hard) 36 :=
  ⟨parity_min easy_min, parity_min hard_min, quadratic_min easy_table.1 easy_profile.2.2,
    quadratic_min hard_table.1 hard_profile.2.2⟩

end Distinctions.Fifty
