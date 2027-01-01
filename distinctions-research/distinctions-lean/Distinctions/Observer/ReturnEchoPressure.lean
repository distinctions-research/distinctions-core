module

public import Distinctions.Observer.ReturnEchoCalendar
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# One supply schedule minimizes every prefix

A set of cuts charges each waiting interval once, at its first hit.
The maximum charge after subtracting spare capacities is the pressure.
Appending one cut to an optimal set shows that the pressure itself
passes all dated tests. Conversely, removing the last cut bounds every
charge by any supply passing those tests.

This proves the integral scheduling duality directly. No relaxation or
rounding is needed, and the certificate works for changing capacities.
-/

namespace Distinctions.Observer.ReturnEcho.Calendar
open Finset
variable {ι : Type*} (C : Calendar ι)

def hit (S : Finset ℕ) : Finset ι :=
  C.jobs.filter fun i => ∃ t ∈ S, C.due i < t ∧ t < C.echo i

def charge (S : Finset ℕ) : ℕ :=
  (C.hit S).card - ∑ t ∈ S, C.spare t

theorem maximizer (T : ℕ) :
    ∃ S ⊆ Ioc 0 T, ∀ R ⊆ Ioc 0 T, C.charge R ≤ C.charge S := by
  have ne : (Ioc 0 T).powerset.Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨S,hS,h⟩ := (Ioc 0 T).powerset.exists_max_image C.charge ne
  exact ⟨S,mem_powerset.mp hS,fun R hR => h R (mem_powerset.mpr hR)⟩

noncomputable def pressure (T : ℕ) : ℕ :=
  C.charge (C.maximizer T).choose

theorem certificate {T : ℕ} {S : Finset ℕ} (hS : S ⊆ Ioc 0 T) :
    C.charge S ≤ C.pressure T :=
  (C.maximizer T).choose_spec.2 S hS

theorem tight (T : ℕ) :
    ∃ S ⊆ Ioc 0 T, (C.hit S).card = C.pressure T + ∑ t ∈ S, C.spare t := by
  by_cases h : C.pressure T = 0
  · exact ⟨∅, empty_subset _, by simp [hit,h]⟩
  · refine ⟨_, (C.maximizer T).choose_spec.1, ?_⟩
    unfold pressure charge at h ⊢
    omega

theorem zero : C.pressure 0 = 0 := by
  obtain ⟨S,hS,h⟩ := C.tight 0
  have : S = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨i,hi⟩
    have := mem_Ioc.mp (hS hi)
    omega
  simpa [this,hit] using h.symm

theorem rising : Monotone C.pressure := by
  intro a b hab
  apply C.certificate
  intro i hi
  obtain ⟨hp,hu⟩ := mem_Ioc.mp ((C.maximizer a).choose_spec.1 hi)
  exact mem_Ioc.mpr ⟨hp,hu.trans hab⟩

/-- A cut appended after a sees at least the jobs due from a onwards.
It sees exactly those additional jobs if a was the previous cut. -/
theorem append {S : Finset ℕ} {a t : ℕ} (hS : S ⊆ Ioc 0 a) (hat : a < t) :
    (C.hit S).card + C.work a t t ≤ (C.hit (insert t S)).card ∧
    (a = 0 ∨ a ∈ S → (C.hit (insert t S)).card = (C.hit S).card + C.work a t t) := by
  classical
  let n := C.jobs.filter fun i => a ≤ C.due i ∧ C.due i < t ∧ t < C.echo i
  have dj : Disjoint (C.hit S) n := by
    refine disjoint_left.mpr fun i hi hn => ?_
    obtain ⟨u,hu,hd,_⟩ := (mem_filter.mp hi).2
    have := (mem_Ioc.mp (hS hu)).2
    have := (mem_filter.mp hn).2.1
    omega
  have sub : C.hit S ∪ n ⊆ C.hit (insert t S) := by
    intro i hi
    rcases mem_union.mp hi with ho|hn
    · obtain ⟨hj,u,hu,h⟩ := mem_filter.mp ho
      exact mem_filter.mpr ⟨hj,u,mem_insert_of_mem hu,h⟩
    · obtain ⟨hj,_,hd,he⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hj,t,mem_insert_self _ _,hd,he⟩
  have eq : (C.hit S).card + C.work a t t = (C.hit S ∪ n).card :=
    (card_union_of_disjoint dj).symm
  rw [eq]
  refine ⟨card_le_card sub,fun prev => congrArg card (Subset.antisymm ?_ sub)⟩
  intro i hi
  obtain ⟨hj,u,hu,hd,he⟩ := mem_filter.mp hi
  rcases mem_insert.mp hu with rfl|hu
  · by_cases ha : a ≤ C.due i
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,ha,hd,he⟩)
    · have haS := prev.resolve_left (by omega)
      exact mem_union_left _ (mem_filter.mpr ⟨hj,a,haS,by omega,by omega⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hj,u,hu,hd,he⟩)

theorem pressure_passes (T : ℕ) : C.Tests C.pressure T := by
  intro a t hat _
  obtain ⟨S,hS,h⟩ := C.tight a
  have hnew : t ∉ S := fun ht => not_le.mpr hat (mem_Ioc.mp (hS ht)).2
  have cert : C.charge (insert t S) ≤ C.pressure t := by
    apply C.certificate
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_Ioc.mpr ⟨by omega,le_rfl⟩
    obtain ⟨hp,hu⟩ := mem_Ioc.mp (hS hi)
    exact mem_Ioc.mpr ⟨hp,hu.trans hat.le⟩
  unfold charge at cert
  rw [sum_insert hnew] at cert
  have := (C.append hS hat).1
  omega


/-- Every selected interval is counted at its first hit. Removing the last
cut separates the final packet block from all earlier charges. -/
theorem lower {Q : ℕ → ℕ} {T : ℕ} (inc : Monotone Q) (tests : C.Tests Q T)
    (S : Finset ℕ) (b : ℕ) (hb : b ≤ T) (hs : S ⊆ Ioc 0 b) :
    (C.hit S).card ≤ Q b + ∑ t ∈ S, C.spare t := by
  induction b using Nat.strong_induction_on generalizing S with
  | h b ih =>
    by_cases hS : S.Nonempty
    · let t := S.max' hS
      have ht : t ∈ S := S.max'_mem hS
      obtain ⟨pos,tb⟩ := mem_Ioc.mp (hs ht)
      let R := S.erase t
      let prior := insert 0 R
      have h0 : prior.Nonempty := ⟨0,mem_insert_self _ _⟩
      let a := prior.max' h0
      have ha : a = 0 ∨ a ∈ R := mem_insert.mp (prior.max'_mem h0)
      have hat : a < t := by
        rcases ha with h|h
        · omega
        obtain ⟨hne,hi⟩ := mem_erase.mp h
        exact lt_of_le_of_ne (S.le_max' a hi) hne
      have hR : R ⊆ Ioc 0 a := by
        intro i hi
        have him : i ∈ S := (mem_erase.mp hi).2
        exact mem_Ioc.mpr ⟨(mem_Ioc.mp (hs him)).1,prior.le_max' i (mem_insert_of_mem hi)⟩
      have tail := (C.append hR hat).2 ha
      rw [show insert t R = S from insert_erase ht] at tail
      have old := ih a (by omega) R (by omega) hR
      have block := tests a t hat (tb.trans hb)
      have budget := inc tb
      have cost : (∑ i ∈ R, C.spare i) + C.spare t = ∑ i ∈ S, C.spare i :=
        sum_erase_add _ _ ht
      omega
    · rw [not_nonempty_iff_eq_empty.mp hS]
      simp [hit]

theorem minimal {Q : ℕ → ℕ} {T : ℕ} (inc : Monotone Q) (tests : C.Tests Q T) :
    C.pressure T ≤ Q T := by
  obtain ⟨S,hs,h⟩ := C.tight T
  have := C.lower inc tests S T le_rfl hs
  omega

/-- The cumulative number of blanks can attain the cut maximum at all
horizons with one and the same trajectory. -/
theorem optimal [DecidableEq ι] :
    C.pressure 0 = 0 ∧ Monotone C.pressure ∧
    (∀ T, C.Legal C.pressure T (C.run C.pressure) ∧ C.Fits (C.run C.pressure) T) ∧
    ∀ Q T, Monotone Q → C.Feasible Q T → C.pressure T ≤ Q T := by
  refine ⟨C.zero,C.rising,fun T => ⟨C.legal _ T,C.sufficient _ (C.pressure_passes T)⟩,?_⟩
  exact fun _ _ inc h => C.minimal inc (necessary inc h)

end Distinctions.Observer.ReturnEcho.Calendar
