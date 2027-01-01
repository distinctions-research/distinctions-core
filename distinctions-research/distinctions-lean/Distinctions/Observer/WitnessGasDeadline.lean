module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Moving the requested coordinates across a fixed cut

Coordinates are already in a nested basis, ordered by decreasing depth.
One round per link. A slot gives the distance back from the deadline
and a wire index. A lost coordinate need not be transmitted at all.
-/
namespace Distinctions.Observer.WitnessGas.Deadline

open Finset

variable {r b H e : Nat} (d : Fin r → Nat)

def suffix (u : Nat) : Finset (Fin r) := univ.filter fun i => u ≤ d i

def Cuts (b H e : Nat) : Prop :=
  ∀ u, (suffix d u).card ≤ (H+1-u)*b + e

structure Schedule (b H e : Nat) where
  lost : Finset (Fin r)
  few : lost.card ≤ e
  slot : Fin r → Nat × Nat
  wire : ∀ i, i ∉ lost → (slot i).2 < b
  time : ∀ i, i ∉ lost → d i + (slot i).1 ≤ H
  unique : ∀ i j, i ∉ lost → j ∉ lost → slot i = slot j → i = j

theorem necessary (s : Schedule d b H e) : Cuts d b H e := by
  intro u
  have h : ((suffix d u) \ s.lost).card ≤ (range (H+1-u) ×ˢ range b).card := by
    apply card_le_card_of_injOn s.slot
    · intro i hi
      obtain ⟨a,c⟩ := mem_sdiff.mp hi
      have le := (mem_filter.mp a).2
      have bound := s.time i c
      exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (s.wire i c)⟩
    · intro i hi j hj
      exact s.unique i j (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2
  rw [card_product,card_range,card_range] at h
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add h s.few)

theorem before (order : ∀ ⦃i j : Fin r⦄, i ≤ j → d j ≤ d i) (i : Fin r) : i.val+1 ≤ (suffix d (d i)).card := by
  let f : Fin (i.val+1) → Fin r := Fin.castLE i.isLt
  have h : (univ : Finset (Fin (i.val+1))).card ≤ (suffix d (d i)).card := by
    apply card_le_card_of_injOn f
    · intro j _
      exact mem_filter.mpr ⟨mem_univ _,order (show f j ≤ i from Nat.le_of_lt_succ j.isLt)⟩
    · intro j _ k _ e
      exact Fin.ext (congrArg (@Fin.val r) e)
  simpa using h

def skipped (r e : Nat) := (univ : Finset (Fin r)).filter fun i => i.val < e

theorem skip_bound : (skipped r e).card ≤ e := by
  have h : (skipped r e).card ≤ (range e).card := by
    apply card_le_card_of_injOn Fin.val
    · exact fun _ hi => mem_range.mpr (mem_filter.mp hi).2
    · exact fun _ _ _ _ hi => Fin.ext hi
  rwa [card_range] at h

def position (b e : Nat) (i : Fin r) := ((i.val-e)/b, (i.val-e)%b)

theorem present {i : Fin r} (h : i ∉ skipped r e) : e ≤ i.val := by
  simp [skipped] at h
  exact h

def pack (positive : 0 < b) (order : ∀ ⦃i j : Fin r⦄, i ≤ j → d j ≤ d i) (cuts : Cuts d b H e) : Schedule d b H e where
  lost := skipped r e
  few := skip_bound
  slot := position b e
  wire := fun _ _ => Nat.mod_lt _ positive
  time := by
    intro i hi
    have prior := present hi
    have bound := (before d order i).trans (cuts (d i))
    have div : (i.val-e)/b < H+1-d i := (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
    have lower := Nat.zero_le ((i.val-e)/b)
    change d i + (i.val-e)/b ≤ H
    omega
  unique := by
    intro i j hi hj eq
    obtain ⟨p,q⟩ := Prod.mk.inj eq
    have a := Nat.mod_add_div (i.val-e) b
    have c := Nat.mod_add_div (j.val-e) b
    rw [p,q] at a
    have l := present hi
    have v := present hj
    exact Fin.ext (by omega)

theorem exact_schedule (positive : 0 < b) (order : ∀ ⦃i j : Fin r⦄, i ≤ j → d j ≤ d i) :
    Nonempty (Schedule d b H e) ↔ Cuts d b H e :=
  ⟨fun ⟨s⟩ => necessary d s, fun cuts => ⟨pack d positive order cuts⟩⟩

/-- Moving across every link at unit speed realizes the designated
crossing times. The same edge, round and wire imply the same coordinate. -/
theorem no_collision (s : Schedule d b H e) (i j : Fin r)
    (hi : i ∉ s.lost) (hj : j ∉ s.lost)
    (u : Nat) (inside : u ≤ d i ∧ u ≤ d j)
    (same_round : H+1-u-(s.slot i).1 = H+1-u-(s.slot j).1)
    (same_wire : (s.slot i).2 = (s.slot j).2) : i = j := by
  have l := s.time i hi
  have r := s.time j hj
  exact s.unique i j hi hj (Prod.ext (by omega) same_wire)

/-- Complete transcript discrimination, even by an interactive protocol,
forces enough slots for the explicit schedule. -/
theorem transcript (positive : 0 < b) (order : ∀ ⦃i j : Fin r⦄, i ≤ j → d j ≤ d i)
    (separate : ∀ u, ∃ f : Fin (2^(suffix d u).card) → Fin (2^((H+1-u)*b)),
      Function.Injective f) : Nonempty (Schedule d b H 0) := by
  apply (exact_schedule d positive order).mpr
  intro u
  obtain ⟨f,h⟩ := separate u
  have le := Fintype.card_le_of_injective f h
  rw [Fintype.card_fin,Fintype.card_fin] at le
  exact Nat.le_of_not_gt (fun bad =>
    Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) bad) le)

end Distinctions.Observer.WitnessGas.Deadline
