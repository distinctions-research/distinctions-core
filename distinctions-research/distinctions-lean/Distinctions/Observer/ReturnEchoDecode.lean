module

public import Distinctions.Observer.ReturnEchoPressure
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Why coding across jobs cannot beat the calendar

Compare two classical runs with identical final memory and identical
outgoing packets on a block. Live answers agree. Among the waiting jobs
on which the runs differ, take one with latest last read. None of the
differences is visible during the subsequent undo, so memory at that
last read agrees as well. This contradicts readability.

This two-run argument needs no joint reconstruction algorithm. It bounds
the packet capacity of exact reversible classical encodings, including
initial memory correlated with the commands. It does not bound heat.
-/

namespace Distinctions.Observer.ReturnEcho
open Finset
variable {ι : Type*}

abbrev Bits (n : ℕ) := Fin n → Bool

/-- A block of packets may be encoded jointly. The inverse at a step
only needs to determine the previous private state. During a wait the
corresponding command cannot be used as a control. -/
structure Reader (C : Calendar ι) (Q : ℕ → ℕ) (m T : ℕ) where
  born : ι → ℕ
  valid : ∀ i ∈ C.jobs, born i ≤ C.due i
  slots : ∀ t, 0 < t → t ≤ T →
    (C.jobs.filter fun i => born i ≤ t ∧ t ≤ C.due i).card + C.spare t = m
  state : ℕ → (ι → Bool) → Bits m
  packets : (a t : ℕ) → (ι → Bool) → Bits (Q t - Q a)
  read : ∀ {t i x y}, i ∈ C.jobs → born i ≤ t → t ≤ C.due i → t ≤ T →
    state t x = state t y → x i = y i
  undo : ∀ {a b t x y}, a ≤ b → b < t → t ≤ T →
    packets a t x = packets a t y → state (b+1) x = state (b+1) y →
    (∀ i ∈ C.jobs, b+1 ≤ C.due i ∨ C.echo i ≤ b+1 → x i = y i) →
    state b x = state b y

namespace Reader
variable {C : Calendar ι} {Q : ℕ → ℕ} {m T : ℕ} (R : Reader C Q m T)

def live (t : ℕ) : Finset ι :=
  C.jobs.filter fun i => R.born i ≤ t ∧ t ≤ C.due i

variable [DecidableEq ι]

def labels (a t : ℕ) : Finset ι :=
  R.live t ∪ C.jobs.filter fun i => a ≤ C.due i ∧ C.due i < t ∧ t < C.echo i

theorem footprint (a t : ℕ) :
    (R.labels a t).card = (R.live t).card + C.work a t t := by
  unfold labels
  rw [card_union_of_disjoint]
  · rfl
  exact disjoint_left.mpr fun _ h k =>
    (not_lt.mpr (mem_filter.mp h).2.2) (mem_filter.mp k).2.2.1

theorem separate {a t : ℕ} {x y : ι → Bool} (ht : t ≤ T)
    (outside : ∀ i ∉ R.labels a t, x i = y i)
    (mem : R.state t x = R.state t y)
    (out : R.packets a t x = R.packets a t y) : x = y := by
  let differences := (R.labels a t).filter fun i => x i ≠ y i
  have diff {i} (h : x i ≠ y i) : i ∈ differences :=
    mem_filter.mpr ⟨by_contra fun h' => h (outside i h'), h⟩
  have waiting : ∀ i ∈ differences, i ∈ C.jobs ∧ a ≤ C.due i ∧ C.due i < t ∧ t < C.echo i := by
    intro i hi
    obtain ⟨hin,hne⟩ := mem_filter.mp hi
    rcases mem_union.mp hin with hl|hw
    · obtain ⟨hj,hb,hd⟩ := mem_filter.mp hl
      exact (hne (R.read hj hb hd ht mem)).elim
    · exact mem_filter.mp hw
  funext j
  by_contra hj
  obtain ⟨i,hi,last⟩ := differences.exists_max_image C.due ⟨j,diff hj⟩
  obtain ⟨job,lo,up,_⟩ := waiting i hi
  have old : R.state (C.due i) x = R.state (C.due i) y := by
    refine Nat.decreasingInduction' (P := fun b => R.state b x = R.state b y)
      ?_ up.le mem
    intro b hbt hib next
    refine R.undo (lo.trans hib) hbt ht out next ?_
    intro k _ seen
    by_contra hk
    have endBy := last k (diff hk)
    have late := (waiting k (diff hk)).2.2.2
    omega
  exact (mem_filter.mp hi).2 (R.read job (R.valid i job) le_rfl (up.le.trans ht) old)

include R

/-- With the other commands fixed, all words on the block labels must
fit into the memory state together with its departing packets. -/
theorem tests (inc : Monotone Q) : C.Tests Q T := by
  intro a t hat ht
  let S := R.labels a t
  let fill : (↥S → Bool) → ι → Bool := fun w i => if h : i ∈ S then w ⟨i,h⟩ else false
  let pack := fun w => (R.state t (fill w), R.packets a t (fill w))
  have inj : Function.Injective pack := by
    intro u v h
    have same : fill u = fill v := R.separate ht
      (fun i hi => by simp [fill,show i ∉ S from hi]) (congrArg Prod.fst h) (congrArg Prod.snd h)
    funext i
    simpa [fill,i.property] using congrFun same i.val
  have cap := Fintype.card_le_of_injective pack inj
  simp only [Bits, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_bool, Fintype.card_fin, ← Nat.pow_add] at cap
  have bound := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp cap
  change (R.labels a t).card ≤ m + (Q t - Q a) at bound
  rw [R.footprint] at bound
  have eq : (R.live t).card + C.spare t = m := R.slots t (by omega) ht
  have := inc hat.le
  omega

theorem converse (inc : Monotone Q) : C.pressure T ≤ Q T :=
  C.minimal inc (R.tests inc)

end Reader
end Distinctions.Observer.ReturnEcho
