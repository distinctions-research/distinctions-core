module

public import Distinctions.Arrow.Involutions
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# The two eight-state reversal tables

Which_Reversal.md, opening example and §3, Theorem 2. The three bits of a
state are ordered from most to least significant. Integer weights keep
the exhaustive check exact. The two row denominators are 16 and 20.
-/

namespace Distinctions.Arrow

abbrev State := Fin 8

def states : List State := [0, 1, 2, 3, 4, 5, 6, 7]

theorem states_nodup : states.Nodup := by decide

theorem mem_states : ∀ x : State, x ∈ states := by decide

def candidates := enumerate 8 states

theorem candidates_nodup : candidates.Nodup := enumerate_nodup _ states_nodup

theorem mem_candidates_iff (f : State → State) :
    f ∈ candidates ↔ Function.Involutive f := by
  constructor
  · exact fun h => (enumerate_sound states_nodup h).1
  · intro hf
    obtain ⟨g, hg, he⟩ := enumerate_complete (n := 8) states states_nodup
      (by decide) f hf (fun x _ => mem_states (f x))
    rwa [← show g = f from funext fun x => he x (mem_states x)]

/-- The two link scores compare the first two bits of x with the final
two bits of y, in order. -/
def scores (x y : State) : Bool × Bool :=
  (x.val / 4 == y.val / 2 % 2, x.val / 2 % 2 == y.val % 2)

/-- The symmetric score law is (1,1,1,5)/8 in order 00,01,10,11.
The two links both succeed exactly when the two-bit windows match. -/
def symmetric (x y : State) : ℕ :=
  if x.val / 2 = y.val % 4 then 5 else 1

theorem symmetric_scores : ∀ x y : State,
    symmetric x y = if scores x y = (true, true) then 5 else 1 := by decide

/-- The asymmetric score law is (1,2,1,6)/10 in the same order. -/
def asymmetric (x y : State) : ℕ :=
  if x.val / 4 = y.val / 2 % 2 then
    if x.val / 2 % 2 = y.val % 2 then 6 else 1
  else
    if x.val / 2 % 2 = y.val % 2 then 2 else 1

theorem asymmetric_scores : ∀ x y : State,
    asymmetric x y =
      if scores x y = (true, true) then 6 else
        if scores x y = (false, true) then 2 else 1 := by decide

def invariant (w : State → State → ℕ) (f : State → State) : Bool :=
  states.all fun x => states.all fun y => w x y == w (f y) (f x)

def survivors (w : State → State → ℕ) := candidates.filter (invariant w)

theorem survivors_nodup (w : State → State → ℕ) : (survivors w).Nodup :=
  candidates_nodup.filter _

theorem mem_survivors_iff (w : State → State → ℕ) (f : State → State) :
    f ∈ survivors w ↔ Function.Involutive f ∧ ∀ x y, w x y = w (f y) (f x) := by
  simp [survivors, mem_candidates_iff, invariant, List.all_eq_true, mem_states]

/-- Reverse the three positions. -/
def reflect (x : State) : State :=
  ⟨x.val % 2 * 4 + (x.val / 2) % 2 * 2 + x.val / 4, by omega⟩

/-- Reverse the positions and simultaneously complement all bits. -/
def flipReflect (x : State) : State := ⟨7 - (reflect x).val, by omega⟩

/-- Display a function by its values on all eight states. -/
def table (f : State → State) := states.map f

theorem table_injective : Function.Injective table := by
  intro f g he
  exact funext fun x => (List.map_inj_left.mp he) x (mem_states x)

section KernelChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem count : candidates.length = 764 := by decide +kernel

theorem symmetric_tables :
    (survivors symmetric).map table = [table reflect, table flipReflect] := by
  decide +kernel

theorem asymmetric_count : (survivors asymmetric).length = 0 := by decide +kernel

end KernelChecks

theorem symmetric_count : (survivors symmetric).length = 2 := by
  rw [← List.length_map (f := table), symmetric_tables]
  rfl

theorem mem_symmetric_iff (f : State → State) :
    f ∈ survivors symmetric ↔ f = reflect ∨ f = flipReflect := by
  have h : table f ∈ (survivors symmetric).map table ↔ f ∈ survivors symmetric := by
    simp [List.mem_map, table_injective.eq_iff]
  rw [← h, symmetric_tables]
  simp [table_injective.eq_iff]

theorem not_mem_asymmetric (f : State → State) : f ∉ survivors asymmetric := by
  rw [List.length_eq_zero_iff.mp asymmetric_count]
  simp

end Distinctions.Arrow
