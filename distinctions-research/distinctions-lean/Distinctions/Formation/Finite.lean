module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# The four-slot extinction-time certificate

How a System Forms §19 and lab/finite.py, exact_check. Each slot is vacant
(0), positive (1), or negative (2). We test the proposed value function
against the microscopic generator, independently of the folded generator
that produced its seven entries. No floating-point arithmetic is used.
-/

namespace Distinctions.Formation

abbrev Slot := Fin 3
abbrev Config := Slot × Slot × Slot × Slot

def slots : List Slot := [0, 1, 2]

def configs : List Config :=
  slots.flatMap fun a => slots.flatMap fun b =>
    slots.flatMap fun c => slots.map fun d => (a, b, c, d)

def atSite (g : Config) : Fin 4 → Slot
  | 0 => g.1
  | 1 => g.2.1
  | 2 => g.2.2.1
  | 3 => g.2.2.2

def edit (g : Config) (i : Fin 4) (v : Slot) : Config :=
  match i with
  | 0 => (v, g.2.1, g.2.2.1, g.2.2.2)
  | 1 => (g.1, v, g.2.2.1, g.2.2.2)
  | 2 => (g.1, g.2.1, v, g.2.2.2)
  | 3 => (g.1, g.2.1, g.2.2.1, v)

def sites : List (Fin 4) := [0, 1, 2, 3]

def count (g : Config) (v : Slot) : ℕ :=
  (sites.filter fun i => atSite g i == v).length

def active (g : Config) := 4 - count g 0

def liveConfigs := configs.filter fun g => 2 ≤ active g

theorem all_configs (g : Config) : g ∈ configs := by
  have h : ∀ v : Slot, v ∈ slots := by decide
  obtain ⟨a, b, c, d⟩ := g
  exact List.mem_flatMap.mpr ⟨a, h _, List.mem_flatMap.mpr ⟨b, h _,
    List.mem_flatMap.mpr ⟨c, h _, List.mem_map.mpr ⟨d, h _, rfl⟩⟩⟩⟩

theorem mem_live (g : Config) : g ∈ liveConfigs ↔ 2 ≤ active g := by
  simp [liveConfigs, all_configs]

theorem live_nodup : liveConfigs.Nodup := by decide +kernel

theorem live_count : liveConfigs.length = 72 := by decide +kernel

def denominator : ℤ := 370425600

/-- The mean multiplied by a common denominator. Counts are folded by
simultaneous reversal of all effective signs. -/
def numerator (g : Config) : ℤ :=
  match active g, max (count g 1) (count g 2) with
  | 2, 1 => 199332231
  | 2, 2 => 301121991
  | 3, 2 => 387591311
  | 3, 3 => 482311311
  | 4, 2 => 480197711
  | 4, 3 => 503877711
  | 4, 4 => 574917711
  | _, _ => 0

def mean (g : Config) : ℚ := (numerator g : ℚ) / denominator

/-- Birth rate times 1600 for a single ordered triple and one newborn sign.
The trial rate is 6/16. The two independent noise factors have denominator
10 each. Equal parents require a positive first noise, and a newborn that
copies its first parent requires a positive second noise. -/
def birthWeight (g : Config) (i j k : Fin 4) (v : Slot) : ℤ :=
  if i ≠ j ∧ atSite g i ≠ 0 ∧ atSite g j ≠ 0 ∧ atSite g k = 0 then
    let e : ℤ := if atSite g i = atSite g j then 9 else 1
    let f : ℤ := if atSite g i = v then 9 else 1
    6 * e * f
  else 0

def birthTerm (V : Config → ℤ) (g : Config) (i j k : Fin 4) (v : Slot) : ℤ :=
  birthWeight g i j k v * (V g - V (edit g k v))

def births (g : Config) (v : Slot) : ℤ :=
  (sites.map fun i => (sites.map fun j => (sites.map fun k =>
    birthWeight g i j k v).sum).sum).sum

/-- The two aggregate rates in lab/finite.py, evaluated independently
from the ordered triples. Both rates are scaled by 1600. -/
def rates (g : Config) : Prop :=
  let n := (active g : ℤ)
  let s := (count g 1 : ℤ) - count g 2
  births g 1 + births g 2 = 60 * (4 - n) * (5*n*n + 4*s*s - 9*n) ∧
    births g 1 - births g 2 = 432 * (4 - n) * (n - 1) * s

instance (g : Config) : Decidable (rates g) := by
  unfold rates
  infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem all_rates (g : Config) : rates g := by
  have h : configs.all (fun x => decide (rates x)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h g (all_configs g))

/-- Minus the killed generator, multiplied by 1600. A death at any
occupied site has rate one. Vacancy forces k to differ from both parents. -/
def loss (V : Config → ℤ) (g : Config) : ℤ :=
  let death := (sites.map fun i =>
    if atSite g i = 0 then 0 else V g - V (edit g i 0)).sum
  let birth := (sites.map fun i => (sites.map fun j => (sites.map fun k =>
    birthTerm V g i j k 1 + birthTerm V g i j k 2).sum).sum).sum
  1600 * death + birth

def check (g : Config) : Bool :=
  if 2 ≤ active g then loss numerator g == 1600 * denominator else numerator g == 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem certificate : configs.all check = true := by decide +kernel

/-- Every live state satisfies the Bellman equation, with zero boundary
values on the killed states. -/
theorem bellman (g : Config) :
    (2 ≤ active g → loss numerator g = 1600 * denominator) ∧
    (active g ≤ 1 → numerator g = 0) := by
  have h := List.all_eq_true.mp certificate g (all_configs g)
  by_cases hg : 2 ≤ active g
  · exact ⟨fun _ => by simpa [check, hg] using h, by omega⟩
  · exact ⟨by omega, fun _ => by simpa [check, hg] using h⟩

theorem aligned_mean : mean (1, 1, 1, 1) = 191639237 / 123475200 := by decide +kernel

end Distinctions.Formation
