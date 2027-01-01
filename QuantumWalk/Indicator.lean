module

public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A cycle indicator from one-dimensional characters

Fix a marked point. A permutation is transitive precisely when its only invariant
subset avoiding the marked point is empty. On invariant subsets use the weight
`(-1)^card` times the sign of the restricted permutation. Adding a whole orbit
changes this weight by a factor of -1, even for a singleton orbit. Toggling any
orbit away from the marked point therefore cancels the entire sum unless the
permutation is transitive.

This is the inclusion-exclusion expansion of the full-cycle indicator. Each term
uses a one-dimensional representation of a set stabilizer.
-/

noncomputable section
open Equiv Equiv.Perm
open scoped Classical symmDiff

namespace ShuffleWalk

variable {A : Type*}

/-- The setwise stabilizer of a subset of the letters. -/
def stab (B : Finset A) : Subgroup (Perm A) where
  carrier := {p | ∀ x, x ∈ B ↔ p x ∈ B}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {_ _} hp hq x => (hq x).trans (hp _)
  inv_mem' := by
    intro p hp x
    simpa using (hp (p⁻¹ x)).symm

theorem mem_stab {B : Finset A} {p : Perm A} :
    p ∈ stab B ↔ ∀ x, x ∈ B ↔ p x ∈ B := Iff.rfl

variable [DecidableEq A]

/-- Restrict to B, extending by the identity on the other letters. -/
def part (B : Finset A) (p : stab B) : Perm A :=
  ofSubtype (p.val.subtypePerm (p := fun x => x ∈ B) (fun x => (mem_stab.mp p.property x).symm))

private theorem part_apply (B : Finset A) (p : stab B) (x : A) :
    part B p x = if x ∈ B then p.val x else x := by
  unfold part
  split
  · exact ofSubtype_apply_of_mem _ ‹x ∈ B›
  · exact ofSubtype_apply_of_not_mem _ ‹x ∉ B›

private theorem part_mul (B : Finset A) (p q : stab B) :
    part B (p*q) = part B p * part B q := by
  ext x
  rw [mul_apply, part_apply, part_apply, part_apply]
  by_cases hx : x ∈ B
  · simp only [hx, ite_true, (mem_stab.mp q.property x).mp hx, Subgroup.coe_mul, mul_apply]
  · simp only [ite_eq_right hx]

variable [Fintype A]

/-- Sign on the chosen letters. The complement contributes the trivial character. -/
def stabSign (B : Finset A) : stab B →* ℂ where
  toFun p := ((sign (part B p) : ℤ) : ℂ)
  map_one' := by
    have h : part B 1 = 1 := by ext x; simp [part_apply]
    simp [h]
  map_mul' p q := by simp [part_mul]

theorem norm_stabSign (B : Finset A) (p : stab B) : ‖stabSign B p‖ = 1 := by
  change ‖((sign (part B p) : ℤ) : ℂ)‖ = 1
  rcases Int.units_eq_one_or (sign (part B p)) with h | h <;> simp [h]

private def term (p : Perm A) (B : Finset A) : ℂ :=
  if hp : p ∈ stab B then (-1 : ℂ)^B.card * stabSign B ⟨p,hp⟩ else 0

private theorem term_empty (p : Perm A) : term p ∅ = 1 := by
  have h : p ∈ stab (∅ : Finset A) := mem_stab.mpr (by simp)
  have hp : part ∅ ⟨p,h⟩ = 1 := by ext x; simp [part_apply]
  simp [term, h, stabSign, hp]

private theorem term_union {p : Perm A} {B C : Finset A} (hp : p ∈ stab B)
    (hq : p ∈ stab C) (hd : Disjoint B C) :
    term p (B ∪ C) = term p B * term p C := by
  have hu : p ∈ stab (B ∪ C) := by
    refine mem_stab.mpr fun x => ?_
    rw [Finset.mem_union, Finset.mem_union, mem_stab.mp hp x, mem_stab.mp hq x]
  have hi : part (B ∪ C) ⟨p, hu⟩ = part B ⟨p,hp⟩ * part C ⟨p,hq⟩ := by
    ext x
    rw [mul_apply, part_apply, part_apply, part_apply]
    by_cases hx : x ∈ C
    · have hc : p x ∉ B := (mem_stab.mp hp x).not.mp (Finset.disjoint_left.mp hd.symm hx)
      simp [hx,hc]
    · simp [hx]
  simp only [term, dite_eq_left hp, dite_eq_left hq, dite_eq_left hu, Finset.card_union_of_disjoint hd, pow_add]
  have hsign : stabSign (B ∪ C) ⟨p,hu⟩ = stabSign B ⟨p,hp⟩ * stabSign C ⟨p,hq⟩ := by
    simp [stabSign,hi]
  rw [hsign]
  ring

private def orb (p : Perm A) (b : A) := Finset.univ.filter (p.SameCycle b)

private theorem mem_orb {p : Perm A} {b x : A} : x ∈ orb p b ↔ p.SameCycle b x := by
  simp [orb]

private theorem orb_stable (p : Perm A) (b : A) : p ∈ stab (orb p b) :=
  mem_stab.mpr fun _ => by simp [mem_orb]

private theorem term_orb (p : Perm A) (b : A) : term p (orb p b) = -1 := by
  have hi : part (orb p b) ⟨p,orb_stable p b⟩ = p.cycleOf b := by
    ext x
    rw [part_apply, cycleOf_apply]
    simp [mem_orb]
  rw [term, dite_eq_left (orb_stable p b)]
  change (-1 : ℂ) ^ (orb p b).card * ((sign (part _ _) : ℤ) : ℂ) = -1
  rw [hi]
  by_cases h : p b = b
  · have hs : orb p b = {b} := by
      ext x
      rw [mem_orb, Finset.mem_singleton]
      exact ⟨fun hx => (hx.eq_of_left h).symm, fun hx => hx.symm.sameCycle p⟩
    simp [hs, (cycleOf_eq_one_iff p).mpr h]
  · have hs : (p.cycleOf b).supportFinset = orb p b := by
      ext x
      rw [mem_supportFinset_cycleOf_iff' h, mem_orb]
    rw [(isCycle_cycleOf p h).sign, hs]
    simp only [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one,
      Int.cast_neg, Int.cast_pow, Int.cast_one, mul_neg, ← mul_pow, one_pow, mul_one, neg_neg]

private theorem stab_toggle {p : Perm A} {B : Finset A} (hp : p ∈ stab B) (b : A) :
    p ∈ stab (B ∆ orb p b) := by
  refine mem_stab.mpr fun x => ?_
  simp only [Finset.mem_symmDiff, mem_orb, sameCycle_apply_right, ← mem_stab.mp hp x]

private theorem term_toggle_of_not_mem (p : Perm A) (b : A) (B : Finset A) (hb : b ∉ B) :
    term p (B ∆ orb p b) = -term p B := by
  by_cases hp : p ∈ stab B
  · have hd : Disjoint B (orb p b) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx ho
      obtain ⟨n, rfl⟩ := mem_orb.mp ho
      exact hb ((mem_stab.mp ((stab B).zpow_mem hp n) b).mpr hx)
    rw [hd.symmDiff_eq_sup]
    change term p (B ∪ orb p b) = -term p B
    rw [term_union hp (orb_stable p b) hd, term_orb, mul_neg_one]
  · have hq : p ∉ stab (B ∆ orb p b) := fun h =>
      hp (by simpa only [symmDiff_symmDiff_cancel_right] using stab_toggle h b)
    simp [term,hp,hq]

private theorem term_toggle (p : Perm A) (b : A) (B : Finset A) :
    term p (B ∆ orb p b) = -term p B := by
  by_cases hb : b ∈ B
  · have hn : b ∉ B ∆ orb p b := by simp [Finset.mem_symmDiff,hb,mem_orb,SameCycle.refl]
    have h := term_toggle_of_not_mem p b _ hn
    rw [symmDiff_symmDiff_cancel_right] at h
    rw [h, neg_neg]
  · exact term_toggle_of_not_mem p b B hb

private theorem cycle_indicator_aux (a : A) (p : Perm A) :
    (if ∀ b, p.SameCycle a b then (1 : ℂ) else 0) =
    ∑ B : Finset A, if a ∈ B then 0 else term p B := by
  by_cases h : ∀ b, p.SameCycle a b
  · rw [ite_eq_left h, Finset.sum_eq_single (∅ : Finset A)]
    · simp [term_empty]
    · intro B _ hn
      by_cases ha : a ∈ B
      · simp [ha]
      · have hp : p ∉ stab B := by
          intro hp
          obtain ⟨b,hb⟩ := Finset.ne_empty_iff_nonempty.mp hn
          obtain ⟨n,rfl⟩ := h b
          exact ha ((mem_stab.mp ((stab B).zpow_mem hp n) a).mpr hb)
        simp [ha,term,hp]
    · simp
  · rw [ite_eq_right h]
    obtain ⟨b,hb⟩ := not_forall.mp h
    have ho : a ∉ orb p b := fun e => hb (mem_orb.mp e).symm
    symm
    refine Finset.sum_ninvolution (fun B => B ∆ orb p b) ?_ ?_ (by simp) ?_
    · intro B
      have he : a ∈ B ∆ orb p b ↔ a ∈ B := by simp [Finset.mem_symmDiff,ho]
      by_cases hba : a ∈ B <;> simp [he, term_toggle, hba]
    · intro B _ hB
      have ht : b ∈ B ∆ orb p b ↔ b ∉ B := by simp [Finset.mem_symmDiff,mem_orb,SameCycle.refl]
      change B ∆ orb p b = B at hB
      rw [hB] at ht
      exact iff_not_self ht
    · simp

/-- The full-cycle indicator as a signed sum of stabilizer characters. -/
theorem cycle_indicator (a : A) (p : Perm A) :
    (if ∀ b, p.SameCycle a b then (1 : ℂ) else 0) =
    ∑ B : Finset A, if a ∈ B then 0 else
      if hp : p ∈ stab B then (-1)^B.card * stabSign B ⟨p,hp⟩ else 0 :=
  cycle_indicator_aux a p

/-- Sum a test function over the full cycles by evaluating signed sums on subgroups. -/
theorem cycle_indicator_sum (a : A) (f : Perm A → ℂ) :
    (∑ p : Perm A, if ∀ b, p.SameCycle a b then f p else 0) =
    ∑ B : Finset A, if a ∈ B then 0 else
      (-1)^B.card * ∑ p : stab B, stabSign B p * f p.val := by
  calc
    _ = ∑ p : Perm A, (∑ B : Finset A, if a ∈ B then 0 else term p B) * f p :=
      Finset.sum_congr rfl fun p _ => by rw [← cycle_indicator_aux]; split <;> simp
    _ = ∑ B : Finset A, ∑ p : Perm A, (if a ∈ B then 0 else term p B) * f p := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases ha : a ∈ B
      · simp [ha]
      simp only [ite_eq_right ha]
      rw [Finset.mul_sum]
      symm
      apply Fintype.sum_of_injective (fun p : stab B => p.val) Subtype.val_injective
      · intro p hp
        have h : p ∉ stab B := fun e => hp ⟨⟨p,e⟩,rfl⟩
        simp [term, h]
      · intro p
        simp [term, p.property, mul_assoc]

end ShuffleWalk
