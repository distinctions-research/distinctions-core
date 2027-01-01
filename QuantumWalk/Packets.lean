module

public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Single-cycle blocks in a permutation

An orbit includes its starting point, even if this point is fixed.
We separate the permutation on a chosen orbit from the unrestricted
permutation on its complement. This is used for both probability laws.
-/

open Equiv Equiv.Perm Finset
open scoped Nat
noncomputable section

namespace ShuffleWalk

variable {A : Type*} [Fintype A] [DecidableEq A]

def orbitAt (g : Perm A) (a : A) : Finset A := univ.filter (g.SameCycle a)

@[simp] theorem mem_orbitAt {g : Perm A} {a x : A} :
    x ∈ orbitAt g a ↔ g.SameCycle a x := by simp [orbitAt]

def short (K : ℕ) (A : Type*) [Fintype A] [DecidableEq A] : Finset (Perm A) := by
  classical
  exact univ.filter fun g => ∀ a, (orbitAt g a).card ≤ K

@[simp] theorem mem_short {g : Perm A} {K : ℕ} :
    g ∈ short K A ↔ ∀ a, (orbitAt g a).card ≤ K := by
  classical
  simp [short]

def cycles (A : Type*) [Fintype A] [DecidableEq A] : Finset (Perm A) :=
  univ.filter fun p => ∀ a b, p.SameCycle a b

theorem cycles_iff (p : Perm A) (a : A) :
    p ∈ cycles A ↔ ∀ b, p.SameCycle a b := by
  simp only [cycles, mem_filter, mem_univ, true_and]
  exact ⟨fun h => h a, fun h x y => (h x).symm.trans (h y)⟩

theorem cycle_type {p : Perm A} (h : p ∈ cycles A) (hA : 2 ≤ Fintype.card A) :
    p.cycleType = {Fintype.card A} := by
  have hn : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hA
  have hnfix : ∀ x, p x ≠ x := by
    intro x hx
    obtain ⟨y,hy⟩ := exists_ne x
    exact hy (((cycles_iff p x).mp h y).eq_of_left hx).symm
  obtain ⟨x⟩ := (inferInstance : Nonempty A)
  have hc : p.IsCycle := ⟨x, hnfix x, fun y _ => (cycles_iff p x).mp h y⟩
  have : p.supportFinset = univ := by ext y; simp [mem_supportFinset_iff, hnfix y]
  rw [hc.cycleType, this, card_univ]

theorem cycles_of_type {p : Perm A} (h : p.cycleType = {Fintype.card A}) :
    p ∈ cycles A := by
  have hc : p.IsCycle := card_cycleType_eq_one.mp (by rw [h, Multiset.card_singleton])
  have hs : p.supportFinset = univ := Finset.eq_univ_of_card _ (by
    rw [hc.cycleType] at h
    simpa using h)
  have hm : ∀ x, p x ≠ x := fun x => mem_supportFinset_iff.mp (hs.symm ▸ mem_univ x)
  exact mem_filter.mpr ⟨mem_univ _, fun x y => hc.sameCycle (hm x) (hm y)⟩

theorem all_subsingleton (hle : Fintype.card A ≤ 1) :
    cycles A = univ := by
  ext p
  simp only [cycles, mem_filter, mem_univ, true_and, iff_true]
  exact fun a b => (Fintype.card_le_one_iff.mp hle a b).sameCycle p

theorem cycles_count (A : Type*) [Fintype A] [DecidableEq A] :
    (cycles A).card = (Fintype.card A - 1)! := by
  by_cases h : 2 ≤ Fintype.card A
  · have e : cycles A = univ.filter (fun g : Perm A => g.cycleType = {Fintype.card A}) := by
      ext g
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hg => cycle_type hg h, cycles_of_type⟩
    rw [e, card_of_cycleType_singleton h le_rfl, Nat.choose_self, mul_one]
  · rw [all_subsingleton (by omega), card_univ, Fintype.card_perm]
    rcases show Fintype.card A = 0 ∨ Fintype.card A = 1 by omega with e | e <;> rw [e]
    decide

theorem cycles_conj {p q : Perm A} (hp : p ∈ cycles A) (hq : q ∈ cycles A) :
    IsConj p q := by
  by_cases h : 2 ≤ Fintype.card A
  · exact isConj_of_cycleType_eq ((cycle_type hp h).trans (cycle_type hq h).symm)
  · have he : p = q := Equiv.ext fun x => Fintype.card_le_one_iff.mp (by omega) _ _
    rw [he]

section Blocks
omit [Fintype A]

abbrev Outside (S : Finset A) := {x : A // x ∉ S}

def block (S : Finset A) (p : Perm S × Perm (Outside S)) : Perm A :=
  ofSubtype p.1 * ofSubtype p.2

theorem block_in (S : Finset A) (p : Perm S × Perm (Outside S)) (x : S) :
    block S p x = p.1 x := by
  rw [block, mul_apply, ofSubtype_apply_of_not_mem p.2 (not_not.mpr x.property),
    ofSubtype_apply_coe]

theorem block_out (S : Finset A) (p : Perm S × Perm (Outside S)) (x : Outside S) :
    block S p x = p.2 x := by
  rw [block, mul_apply, ofSubtype_apply_coe, ofSubtype_apply_of_not_mem p.1 (p.2 x).property]

theorem block_injective (S : Finset A) : Function.Injective (block S) := by
  intro p q h
  apply Prod.ext
  · ext x
    exact (block_in S p x).symm.trans ((congrArg (fun f : Perm A => f x) h).trans (block_in S q x))
  · ext x
    exact (block_out S p x).symm.trans ((congrArg (fun f : Perm A => f x) h).trans (block_out S q x))

theorem block_conjugate (S : Finset A) (p r : Perm S) (q : Perm (Outside S)) :
    ofSubtype r * block S (p,q) * (ofSubtype r)⁻¹ = block S (r*p*r⁻¹,q) := by
  rw [← map_inv]
  ext x
  by_cases h : x ∈ S
  · let a : S := ⟨x,h⟩
    change (ofSubtype r * block S (p,q) * ofSubtype r⁻¹) (a : A) = block S (r*p*r⁻¹,q) a
    rw [mul_apply, mul_apply, ofSubtype_apply_coe, block_in, ofSubtype_apply_coe, block_in]
    rfl
  · let b : Outside S := ⟨x,h⟩
    change (ofSubtype r * block S (p,q) * ofSubtype r⁻¹) (b : A) = block S (r*p*r⁻¹,q) b
    rw [mul_apply, mul_apply, ofSubtype_apply_of_not_mem r⁻¹ h, block_out S _ b,
        ofSubtype_apply_of_not_mem r (q b).property, block_out]

theorem block_restrict (g : Perm A) (S : Finset A) (h : ∀ x, g x ∈ S ↔ x ∈ S) :
    block S (g.subtypePerm h, g.subtypePerm (fun x => not_congr (h x))) = g := by
  ext x
  by_cases hx : x ∈ S
  · exact block_in S _ ⟨x,hx⟩
  · exact block_out S _ ⟨x,hx⟩

end Blocks

theorem orbit_invariant (g : Perm A) (a x : A) :
    g x ∈ orbitAt g a ↔ x ∈ orbitAt g a := by simp

theorem orbit_cycle (g : Perm A) (a : A) :
    g.subtypePerm (orbit_invariant g a) ∈ cycles (orbitAt g a) := by
  apply (cycles_iff _ ⟨a,mem_orbitAt.mpr .rfl⟩).mpr
  intro y
  exact sameCycle_subtypePerm.mpr (mem_orbitAt.mp y.property)

theorem short_restrict {g : Perm A} {K : ℕ} (hg : g ∈ short K A)
    {p : A → Prop} [DecidablePred p] (h : ∀ x, p (g x) ↔ p x) :
    g.subtypePerm h ∈ short K (Subtype p) := by
  apply mem_short.mpr
  intro a
  apply le_trans _ (mem_short.mp hg a)
  apply card_le_card_of_injOn (fun x => x.val)
  · intro x hx
    exact mem_orbitAt.mpr (sameCycle_subtypePerm.mp (mem_orbitAt.mp hx))
  · exact Subtype.val_injective.injOn

end ShuffleWalk
