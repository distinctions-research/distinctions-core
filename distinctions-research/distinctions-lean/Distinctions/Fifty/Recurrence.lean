module

public import Distinctions.Fifty.Random

@[expose] public section

/-!
# The elimination recurrence (1)

We state the recurrence as membership of a budget in a set. This also
handles instruments for which no finite collection separates a site.
-/

namespace Distinctions.Fifty.Adaptive
open List

variable {α β : Type*} [DecidableEq α] {D : Finset α}
  {allowed : α → β → Prop} {read : β → α → Bool} {k : ℕ}

/-- A collection of legal probes at a single site separating it from
every other active site. -/
def Isolates (D : Finset α) (allowed : α → β → Prop) (read : β → α → Bool)
    (i : α) (p : Trace α β) : Prop :=
  Legal D allowed p ∧ (∀ e ∈ p, e.1 = i) ∧
    ∀ j ∈ D.erase i, Separates read p i j

private theorem split_length (q : Trace α β) (i : α) :
    (q.filter (fun e => e.1 = i)).length +
      (q.filter (fun e => e.1 ≠ i)).length = q.length := by
  induction q with
  | nil => rfl
  | cons e q ih =>
    by_cases he : e.1 = i <;> simp [he] at * <;> omega

omit [DecidableEq α] in
theorem empty_budget (allowed : α → β → Prop) (read : β → α → Bool) :
    IsLeast (Budgets ∅ allowed read) 0 := by
  refine ⟨budget_iff_trace.mpr ⟨[],by simp [Legal],?_,le_rfl⟩,fun _ _ => Nat.zero_le _⟩
  exact fun π hπ _ => Equiv.Perm.ext (fun i => hπ i (by simp))

theorem recurrence (hne : D.Nonempty) :
    k ∈ Budgets D allowed read ↔
      ∃ i ∈ D, ∃ p : Trace α β, Isolates D allowed read i p ∧
        ∃ b ∈ Budgets (D.erase i) allowed read, p.length + b ≤ k := by
  constructor
  · intro hk
    obtain ⟨q,xs,hq,⟨hn,he,hp⟩,hl⟩ := budget_iff_order.mp hk
    cases xs with
    | nil =>
      rw [← he] at hne
      simp at hne
    | cons i xs =>
      obtain ⟨hni,hnd⟩ := nodup_cons.mp hn
      obtain ⟨hsep,hpw⟩ := pairwise_cons.mp hp
      rw [toFinset_cons] at he
      have hi : i ∈ D := he ▸ Finset.mem_insert_self _ _
      have hd : xs.toFinset = D.erase i := by
        rw [← he,Finset.erase_insert (by simpa using hni)]
      let p := q.filter (fun e => e.1 = i)
      let r := q.filter (fun e => e.1 ≠ i)
      refine ⟨i,hi,p,⟨?_,?_,?_⟩,r.length,budget_iff_order.mpr
        ⟨r,xs,?_,⟨hnd,hd,?_⟩,le_rfl⟩,(split_length q i).le.trans hl⟩
      · exact fun e he => hq e (mem_filter.mp he).1
      · exact fun e he => of_decide_eq_true (mem_filter.mp he).2
      · intro j hj
        obtain ⟨t,ht,h⟩ := hsep j (by rw [← hd,mem_toFinset] at hj; exact hj)
        exact ⟨t,mem_filter.mpr ⟨ht,by simp⟩,h⟩
      · intro e hr
        obtain ⟨hm,hne'⟩ := mem_filter.mp hr
        exact ⟨Finset.mem_erase.mpr ⟨of_decide_eq_true hne',(hq e hm).1⟩,(hq e hm).2⟩
      · apply hpw.imp_of_mem
        intro a b ha _ h
        obtain ⟨t,ht,ht'⟩ := h
        have hai : a ≠ i := fun h => hni (h ▸ ha)
        exact ⟨t,mem_filter.mpr ⟨ht,decide_eq_true hai⟩,ht'⟩
  · rintro ⟨i,hi,p,⟨hleg,_,hsep⟩,b,hb,hk⟩
    obtain ⟨q,xs,hq,⟨hnd,he,hp⟩,hl⟩ := budget_iff_order.mp hb
    have hm (j) (hj : j ∈ xs) : j ∈ D.erase i := by
      rw [← he,mem_toFinset]
      exact hj
    refine budget_iff_order.mpr ⟨p++q,i::xs,?_,⟨hnd.cons (fun h =>
      (Finset.mem_erase.mp (hm i h)).1 rfl),?_,pairwise_cons.mpr ⟨?_,?_⟩⟩,?_⟩
    · intro e h
      rcases mem_append.mp h with h|h
      · exact hleg _ h
      · exact ⟨(Finset.mem_erase.mp (hq e h).1).2,(hq e h).2⟩
    · rw [toFinset_cons,he,Finset.insert_erase hi]
    · intro j hj
      obtain ⟨t,ht,h⟩ := hsep j (hm j hj)
      exact ⟨t,mem_append_left _ ht,h⟩
    · apply hp.imp
      rintro a b ⟨t,ht,h⟩
      exact ⟨t,mem_append_right _ ht,h⟩
    · rw [length_append]
      omega

end Distinctions.Fifty.Adaptive
