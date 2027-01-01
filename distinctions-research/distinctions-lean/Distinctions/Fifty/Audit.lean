module

public import Distinctions.Fifty.Adaptive
public import Distinctions.Fifty.Counterexample
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-!
# Exact adaptive parity costs for Distinctions 50D

This closes the decision-tree reduction left open by the packed certificate
in `Counterexample`. Query indices address the 37 labelled profiles, with
arbitrary permutations of these indices. A legal query reads the column's
bit on the *current* profile at the selected site.

The trace on identity is grouped by site. Every test is oriented so it
accepts its expected answer, using closure under complementation. The
reverse construction flattens any certified elimination plan. Grouping
and flattening both preserve the number of probes, including repeats.
-/

namespace Distinctions.Fifty
open Adaptive List

def active := Finset.range 37

def auditBudgets (columns : List ℕ) : Set ℕ :=
  Budgets active (fun _ v => v ∈ columns) Nat.testBit

namespace Audit

variable {q : Trace ℕ ℕ} {p : Plan} {xs s vs : List ℕ}

private def signed (i v : ℕ) : ℕ :=
  if v.testBit i then v else v ^^^ full

private theorem signed_bit {j : ℕ} (hj : j ∈ active) (i v : ℕ) :
    (signed i v).testBit j = true ↔ v.testBit i = v.testBit j := by
  have hf : full.testBit j = true := by
    rw [full,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Finset.mem_range.mp hj)
  unfold signed
  cases h : v.testBit i <;> cases hj' : v.testBit j <;> simp [Nat.testBit_xor,hf,hj']

private def group (q : Trace ℕ ℕ) (i : ℕ) :=
  (q.filter (fun e => e.1 == i)).map (fun e => signed i e.2)

private def regroup (q : Trace ℕ ℕ) (xs : List ℕ) : Plan :=
  xs.map fun i => (i,group q i)

private theorem group_cost (h : Legal active (fun _ v => v ∈ vs) q) :
    ∑ i ∈ active, (group q i).length = q.length := by
  induction q with
  | nil => simp [group]
  | cons e q ih =>
    have he := (h _ (mem_cons_self ..)).1
    have step (i : ℕ) : (group (e::q) i).length =
        (if e.1 = i then 1 else 0) + (group q i).length := by
      by_cases hi : e.1 = i <;> simp [group, filter_cons, hi,Nat.add_comm]
    simp_rw [step]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos he,ih
      (fun _ hx => h _ (mem_cons_of_mem _ hx)),length_cons,Nat.add_comm]

private theorem regroup_cost (q : Trace ℕ ℕ) (hn : xs.Nodup) :
    cost (regroup q xs) = ∑ i ∈ xs.toFinset, (group q i).length := by
  induction xs with
  | nil => simp [cost,regroup]
  | cons i xs ih =>
    obtain ⟨hi,hn'⟩ := nodup_cons.mp hn
    rw [toFinset_cons, Finset.sum_insert (by simpa using hi),← ih hn']
    rfl

private theorem orient (closed : ∀ v ∈ vs, v ^^^ full ∈ vs)
    (hq : Legal active (fun _ v => v ∈ vs) q)
    (hs : ∀ i ∈ xs, i ∈ active) (hp : xs.Pairwise (Separates Nat.testBit q)) :
    valid vs (regroup q xs) = true := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨hsep,htail⟩ := pairwise_cons.mp hp
    have hi := hs i (mem_cons_self ..)
    have hs' : ∀ j ∈ xs, j ∈ active := fun _ hj => hs _ (mem_cons_of_mem _ hj)
    change valid vs ((i,group q i)::regroup q xs) = true
    rw [valid, Bool.and_eq_true, Bool.and_eq_true, all_eq_true, all_eq_true]
    refine ⟨⟨?_,?_⟩,ih hs' htail⟩
    · intro v hv
      obtain ⟨e,he,rfl⟩ := mem_map.mp hv
      have ha := (hq _ (mem_filter.mp he).1).2
      rw [Bool.and_eq_true,contains_iff_mem]
      refine ⟨?_,(signed_bit hi _ _).mpr rfl⟩
      unfold signed
      split
      · exact ha
      · exact closed _ ha
    · intro e he
      obtain ⟨j,hj,rfl⟩ := mem_map.mp he
      obtain ⟨v,hv,hne⟩ := hsep j hj
      refine any_eq_true.mpr ⟨signed i v,mem_map.mpr ⟨(i,v),mem_filter.mpr
        ⟨hv,by simp⟩,rfl⟩,?_⟩
      rw [Bool.not_eq_true',← Bool.not_eq_true]
      exact fun h => hne ((signed_bit (hs' j hj) i v).mp h)

theorem to_plan (closed : ∀ v ∈ vs, v ^^^ full ∈ vs)
    (hq : Legal active (fun _ v => v ∈ vs) q) (h : Ordered active Nat.testBit q xs) :
    ∃ p, covers p = true ∧ valid vs p = true ∧ cost p = q.length := by
  obtain ⟨hn,he,hp⟩ := h
  have hm : ∀ i, i ∈ xs ↔ i < 37 := by
    intro i
    rw [← mem_toFinset,he,active,Finset.mem_range]
  refine ⟨regroup q xs,?_,orient closed hq (fun i hi =>
    Finset.mem_range.mpr ((hm i).mp hi)) hp,?_⟩
  · have hl := toFinset_card_of_nodup hn
    rw [he,active,Finset.card_range] at hl
    simp only [covers,regroup,sites,length_map, Bool.and_eq_true, beq_iff_eq,
      all_eq_true,decide_eq_true_eq,contains_iff_mem,mem_range]
    refine ⟨⟨hl.symm,?_⟩,fun i hi => ?_⟩
    · intro e hh
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hh
      exact (hm i).mp hi
    · exact mem_map.mpr ⟨(i,_),mem_map.mpr ⟨i,(hm i).mpr hi,rfl⟩,rfl⟩
  · rw [regroup_cost q hn,he,group_cost hq]

private def flattenPlan (p : Plan) : Trace ℕ ℕ :=
  p.flatMap fun e => e.2.map fun t => (e.1,t)

private theorem flatten_length (p : Plan) : (flattenPlan p).length = cost p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨i,t⟩ := e
    rw [cost,← ih]
    simp [flattenPlan]

private theorem flatten_order (hv : valid vs p = true) :
    (sites p).Pairwise (Separates Nat.testBit (flattenPlan p)) := by
  induction p with
  | nil => simp [sites]
  | cons e p ih =>
    obtain ⟨i,t⟩ := e
    simp only [valid,Bool.and_eq_true,all_eq_true,any_eq_true,Bool.not_eq_true'] at hv
    change (i::sites p).Pairwise _
    apply pairwise_cons.mpr
    constructor
    · intro j hj
      obtain ⟨e,he,rfl⟩ := mem_map.mp hj
      obtain ⟨x,hx,hf⟩ := hv.1.2 e he
      have ht := (hv.1.1 x hx).2
      refine ⟨x,?_,?_⟩
      · exact mem_flatMap.mpr ⟨(i,t),mem_cons_self ..,mem_map.mpr ⟨x,hx,rfl⟩⟩
      · rw [ht,hf]
        decide
    · apply (ih hv.2).imp
      rintro a b ⟨x,hx,hne⟩
      exact ⟨x,mem_append_right _ hx,hne⟩

theorem from_plan (hc : covers p = true) (hv : valid vs p = true) :
    cost p ∈ auditBudgets vs := by
  simp only [covers,Bool.and_eq_true,all_eq_true,decide_eq_true_eq,
    contains_iff_mem,mem_range] at hc
  have hsites : (sites p).toFinset = active := by
    ext i
    rw [mem_toFinset,active,Finset.mem_range]
    refine ⟨?_,hc.2 i⟩
    intro h
    obtain ⟨e,he,rfl⟩ := mem_map.mp h
    exact hc.1.2 e he
  have hp := flatten_order hv
  refine budget_iff_order.mpr ⟨flattenPlan p,sites p,?_,⟨?_,hsites,hp⟩,(flatten_length p).le⟩
  · intro x hx
    obtain ⟨e,he,hm⟩ := mem_flatMap.mp hx
    obtain ⟨v,hv',rfl⟩ := mem_map.mp hm
    refine ⟨Finset.mem_range.mpr (hc.1.2 e he),?_⟩
    change v ∈ vs
    clear hp hc hsites hx
    induction p with
    | nil => contradiction
    | cons a p ih =>
      obtain ⟨i,t⟩ := a
      simp only [valid,Bool.and_eq_true,all_eq_true,contains_iff_mem] at hv
      rcases mem_cons.mp he with rfl | he
      · exact (hv.1.1 v hv').1
      · exact ih hv.2 he
  · apply hp.imp
    rintro i j ⟨v,_,hne⟩ rfl
    exact hne rfl

end Audit

/-- An audit may use arbitrary adaptive parity and complemented-parity
tests. Membership in this set means that the stated worst-case budget
suffices for exact identification on all permutations. -/
def parityBudgets (s : List ℕ) := auditBudgets (affine s)

theorem parity_iff_bill (s : List ℕ) (k : ℕ) :
    k ∈ parityBudgets s ↔ ∃ n ∈ bills s, n ≤ k := by
  constructor
  · intro hk
    obtain ⟨q,xs,hq,hxs,hlen⟩ := budget_iff_order.mp hk
    have hfull : full ∈ affine s :=
      masks_cons.mpr (.inr ⟨0,masks_zero _,Nat.zero_xor _⟩)
    obtain ⟨p,hc,hv,hcost⟩ :=
      Audit.to_plan (fun _ h => masks_xor h hfull) hq hxs
    exact ⟨_,⟨p,hc,hv,hcost⟩,hlen⟩
  · rintro ⟨_,⟨p,hc,hv,rfl⟩,hle⟩
    obtain ⟨q,hq,h,hlen⟩ := budget_iff_trace.mp (Audit.from_plan hc hv)
    exact budget_iff_trace.mpr ⟨q,hq,h,hlen.trans hle⟩

theorem parity_min {s : List ℕ} {n : ℕ} (h : IsLeast (bills s) n) :
    IsLeast (parityBudgets s) n := by
  refine ⟨(parity_iff_bill _ _).mpr ⟨n,h.1,le_rfl⟩,?_⟩
  intro k hk
  obtain ⟨m,hm,hk'⟩ := (parity_iff_bill _ _).mp hk
  exact (h.2 hm).trans hk'

/-- The rank versus price gap survives arbitrary adaptive control flow,
with cost measured on the worst actual input permutation. -/
theorem adaptive_rank_vs_parity :
    Table easy ∧ Table hard ∧ Profile easy ∧ Profile hard ∧
      IsLeast (parityBudgets easy) 64 ∧ IsLeast (parityBudgets hard) 65 :=
  ⟨easy_table,hard_table,easy_profile,hard_profile,parity_min easy_min,parity_min hard_min⟩

end Distinctions.Fifty
