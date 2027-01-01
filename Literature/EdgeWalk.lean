module

public import Std

@[expose] public section

/-!
# Two distinct edge probabilities at the same 5-cycle

This finite example uses the ordered-edge Szegedy walk of Avah Banerjee,
*Non-uniform Mixing of Quantum Walks on the Symmetric Group*, arXiv:2311.02843v1,
§§2.2 and 5.3. We use five letters, all ten transpositions, the uniform
superposition over edges leaving the identity, and two complete steps.

An edge indexed by `(g,s)` is the ordered pair of permutations `(g, g s)`.
Letters 0 through 4 correspond to 1 through 5 in the paper. Thus
`cycle` is (12345), and swap indices 0 and 1 are (12) and (13).
The state has signed integer coordinates. Each reflection is multiplied
by 10, so the squared normalization factor after j steps is 10^(4*j+1).
The theorem `normalization` verifies this over the full edge space.

`counterexample` checks the edge probabilities directly by kernel reduction.
It concerns the two specified ordered edges, with the same first endpoint.
No asymptotic mixing statement is part of this file.
-/

namespace EdgeWalk
open Std.Internal

abbrev Letter := Fin 5
abbrev Swap := Fin 10

/-- Transpositions indexed by their two positions in increasing order. -/
def pair : Swap → Letter × Letter
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (0,4)
  | 4 => (1,2)
  | 5 => (1,3)
  | 6 => (1,4)
  | 7 => (2,3)
  | 8 => (2,4)
  | 9 => (3,4)

def moves : List Swap := [0,1,2,3,4,5,6,7,8,9]

theorem all_swaps : moves.Nodup ∧ ∀ s : Swap, s ∈ moves := by decide +kernel

theorem all_pairs :
    (moves.map pair).Nodup ∧ moves.length = 10 ∧
    ∀ i j : Letter, (i,j) ∈ moves.map pair ↔ i < j := by decide +kernel

def flip (s : Swap) (i : Letter) : Letter :=
  if i = (pair s).1 then (pair s).2 else if i = (pair s).2 then (pair s).1 else i

theorem flip_flip : ∀ s i, flip s (flip s i) = i := by decide +kernel

def IsPerm (f : Letter → Letter) : Prop :=
  (∀ i j, f i = f j → i = j) ∧ (∀ j, ∃ i, f i = j)
abbrev Perm := {f : Letter → Letter // IsPerm f}

/-- Right multiplication by a transposition, implemented by swapping inputs. -/
def right (g : Perm) (s : Swap) : Perm :=
  ⟨fun i => g.1 (flip s i), by
    constructor
    · intro i j h
      have h' : flip s i = flip s j := g.2.1 _ _ h
      have h'' := congrArg (flip s) h'
      rwa [flip_flip, flip_flip] at h''
    · intro j
      obtain ⟨i,hi⟩ := g.2.2 j
      exact ⟨flip s i, by change g.1 (flip s (flip s i)) = j; rw [flip_flip, hi]⟩⟩

theorem right_right (g : Perm) (s : Swap) : right (right g s) s = g := by
  apply Subtype.ext
  funext i
  show g.1 (flip s (flip s i)) = g.1 i
  rw [flip_flip]

/-- The 5-cycle in zero-based coordinates. -/
def cycle : Perm :=
  ⟨fun i => i+1, by
    constructor
    · decide +kernel
    · intro j
      exact ⟨j+4, (by decide +kernel : ∀ i : Letter, i + 4 + 1 = i) j⟩⟩

theorem cycle_values : [cycle.1 0, cycle.1 1, cycle.1 2, cycle.1 3, cycle.1 4] =
    [1, 2, 3, 4, 0] := by decide +kernel

theorem distinct_endpoints : right cycle 0 ≠ right cycle 1 := by
  intro h
  have ne : (right cycle 0).1 0 ≠ (right cycle 1).1 0 := by decide +kernel
  exact ne (congrArg (fun g : Perm => g.1 0) h)

/-- Scaled real amplitudes, indexed by first endpoint and move. -/
abbrev State := Perm → Swap → Int

/-- The ten outgoing edges of the identity have equal initial amplitude. -/
def start : State := fun g _ => if ∀ i : Letter, g.1 i = i then 1 else 0

/-- Ten times the reflection about the uniform vector on ten edges. -/
def reflect (v : Swap → Int) (s : Swap) : Int :=
  2 * (moves.map v).sum - 10 * v s

/-- Reflect in each block with a fixed first endpoint. -/
def left (u : State) : State := fun g => reflect (u g)

/-- Reverse ordered edges. The return label is the same by `right_right`. -/
def rev (u : State) : State := fun g s => u (right g s) s

theorem rev_rev (u : State) : rev (rev u) = u := by
  funext g s
  show u (right (right g s) s) s = u g s
  rw [right_right]

/-- First reflect at the first endpoint, then at the second via reversal. -/
def step (u : State) : State := rev (left (rev (left u)))

theorem left_start : left start = (fun g _ => if ∀ i, g.1 i = i then 10 else 0) := by
  funext g s
  by_cases h : ∀ i, g.1 i = i <;> simp [left, start, reflect, h, moves]

private theorem scaled_square (a b : Int) :
    (2*a - 10*b)*(2*a - 10*b) = 4*(a*a) - 40*(a*b) + 100*(b*b) := by
  have exchange (c x d y : Int) : c * x * (d * y) = c * d * (x * y) := by
    rw [Int.mul_assoc, ←Int.mul_assoc x, Int.mul_comm x d, Int.mul_assoc d, ← Int.mul_assoc c]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, exchange 2 a 2 a, exchange 2 a 10 b,
      exchange 10 b 2 a, exchange 10 b 10 b, Int.mul_comm b a]
  omega

def mass (l : List Swap) (v : Swap → Int) := (l.map (fun s => v s * v s)).sum

private theorem mass_affine (a : Int) (v : Swap → Int) (l : List Swap) :
    mass l (fun s => 2*a - 10*v s) =
    4*((l.length : Int)*(a*a)) - 40*(a*(l.map v).sum) + 100*mass l v := by
  induction l with
  | nil => simp [mass]
  | cons s l ih =>
    unfold mass at *
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rw [ih, scaled_square]
    simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.mul_add]
    omega

theorem reflection_mass (v : Swap → Int) :
    mass moves (reflect v) = 100*mass moves v := by
  unfold reflect
  rw [mass_affine, all_pairs.2.1]
  change 4*(10*((moves.map v).sum*(moves.map v).sum)) - _ + _ = _
  omega

def identity : Perm := ⟨fun i => i, by
  constructor
  · exact fun _ _ h => h
  · exact fun j => ⟨j,rfl⟩⟩

/-- Base-five encoding of the tuple of values, used only for finite enumeration. -/
def index (g : Perm) : Nat :=
  (g.1 0).val + 5 * (g.1 1).val + 25 * (g.1 2).val + 125 * (g.1 3).val + 625 * (g.1 4).val

theorem index_inj {g h : Perm} (e : index g = index h) : g = h := by
  unfold index at e
  apply Subtype.ext
  funext i
  have v : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 :=
    (by decide +kernel : ∀ j : Letter, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) i
  rcases v with rfl | rfl | rfl | rfl | rfl <;> apply Fin.ext <;> omega

local instance : DecidableEq Perm := fun g h =>
  if e : index g = index h then isTrue (index_inj e) else isFalse (fun t => e (congrArg index t))

/-- Each permutation appears exactly once. -/
def Enumerates (l : List Perm) : Prop := ∀ g, l.count g = 1

theorem enumeration_exists : ∃ l, Enumerates l := by
  have upto : ∀ n, ∃ l : List Perm, ∀ g, l.count g = if index g < n then 1 else 0 := by
    intro n
    induction n with
    | zero => exact ⟨[], by simp⟩
    | succ n ih =>
      obtain ⟨l,hl⟩ := ih
      by_cases ex : ∃ g, index g = n
      · obtain ⟨h,hh⟩ := ex
        refine ⟨h :: l, ?_⟩
        intro g
        rw [List.count_cons, hl]
        simp only [beq_iff_eq]
        by_cases he : h = g
        · subst g; simp [hh]
        · have hn : index g ≠ n := fun t => he (index_inj (hh.trans t.symm))
          rw [ite_eq_right he]
          split <;> split <;> omega
      · refine ⟨l, ?_⟩
        intro g
        have hn : index g ≠ n := fun h => ex ⟨g,h⟩
        rw [hl]
        split <;> split <;> omega
  obtain ⟨l,hl⟩ := upto 3125
  refine ⟨l, fun g => ?_⟩
  rw [hl, ite_eq_left]
  unfold index
  omega

/-- Sum of squared integer amplitudes over vertices and all outgoing edges. -/
def total (l : List Perm) (u : State) : Int := (l.map (fun g => mass moves (u g))).sum

theorem start_mass (l : List Perm) (hl : Enumerates l) : total l start = 10 := by
  suffices h : ∀ k : List Perm, total k start = 10 * (k.count identity : Int) by
    rw [h,hl]
    decide
  intro k
  induction k with
  | nil => rfl
  | cons g k ih =>
    have he : (∀ i, g.1 i = i) ↔ g = identity :=
      ⟨fun h => Subtype.ext (funext h), fun h => by rw [h]; exact fun _ => rfl⟩
    change mass moves (start g) + total k start = _
    rw [ih, List.count_cons]
    by_cases h : g = identity
    · have hg := he.mpr h
      simp [mass, start, hg, h, moves, identity]
      omega
    · have hg := mt he.mp h
      simp [mass, start, hg, h, moves]

theorem left_mass (l : List Perm) (u : State) : total l (left u) = 100 * total l u := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    change mass moves (reflect (u g)) + total l (left u) = 100 * (mass moves (u g) + total l u)
    rw [reflection_mass, ih, Int.mul_add]

private theorem sum_eq_of_perm (a b : List Int) (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem perm_right (l : List Perm) (hl : Enumerates l) (s : Swap) :
    (l.map (fun g => right g s)).Perm l := by
  apply List.perm_iff_count.mpr
  intro g
  have h : ∀ k : List Perm, (k.map (fun y => right y s)).count g = k.count (right g s) := by
    intro k
    induction k with
    | nil => rfl
    | cons x k ih =>
      have he : right x s = g ↔ x = right g s := by
        constructor
        · intro e
          rw [← e, right_right]
        · intro e
          rw [e, right_right]
      simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, he]
  rw [h, hl, hl]

private theorem mass_split (l : List Perm) (m : List Swap) (s : Swap) (u : State) :
    (l.map (fun g => mass (s::m) (u g))).sum =
    (l.map (fun g => u g s * u g s)).sum + (l.map (fun g => mass m (u g))).sum := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    change u g s * u g s + mass m (u g) + _ = _
    omega

theorem rev_mass (l : List Perm) (hl : Enumerates l) (u : State) : total l (rev u) = total l u := by
  unfold total
  generalize moves = m
  induction m with
  | nil =>
    have he : ∀ g, mass [] (rev u g) = mass [] (u g) := fun _ => rfl
    simp only [he]
  | cons s m ih =>
    rw [mass_split, mass_split, ih]
    have he := sum_eq_of_perm _ _ ((perm_right l hl s).map (fun g => u g s * u g s))
    rw [List.map_map] at he
    exact congrArg (fun a => a + _) he

theorem step_mass (l : List Perm) (hl : Enumerates l) (u : State) :
    total l (step u) = 10000 * total l u := by
  unfold step
  rw [rev_mass l hl, left_mass, rev_mass l hl, left_mass]
  omega

def walk : Nat → State
  | 0 => start
  | j+1 => step (walk j)

/-- The denominator for probabilities is independent of the order of summation. -/
theorem normalization (l : List Perm) (hl : Enumerates l) (j : Nat) :
    total l (walk j) = 10^(4*j+1) := by
  induction j with
  | zero => exact start_mass l hl
  | succ j ih =>
    rw [walk, step_mass l hl, ih, show 4*(j+1)+1 = (((4*j+1)+1)+1)+1+1 by omega,
        Int.pow_succ 10 (4*j+4), Int.pow_succ 10 (4*j+3),
        Int.pow_succ 10 (4*j+2), Int.pow_succ 10 (4*j+1)]
    omega


/-- Exact Born probability in the ordered-edge basis. -/
def probability (j : Nat) (g : Perm) (s : Swap) : Rat :=
  ((walk j g s * walk j g s : Int) : Rat) / (10^(4*j+1) : Int)

theorem probability_eq_ratio (l : List Perm) (hl : Enumerates l)
    (j : Nat) (g : Perm) (s : Swap) :
    probability j g s =
    ((walk j g s * walk j g s : Int) : Rat) / (total l (walk j) : Rat) := by
  rw [normalization l hl]
  rfl

-- Factor out the first reflection, which fixes the initial direction.
set_option maxHeartbeats 3000000 in
theorem amplitude_12 : walk 2 cycle 0 = 1280 := by
  change step (step start) cycle 0 = _
  unfold step
  rw [left_start]
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem amplitude_13 : walk 2 cycle 1 = 720 := by
  change step (step start) cycle 1 = _
  unfold step
  rw [left_start]
  decide +kernel

theorem probability_12 : probability 2 cycle 0 = 16384 / 10000000 := by
  unfold probability
  rw [amplitude_12]
  decide +kernel

theorem probability_13 : probability 2 cycle 1 = 5184 / 10000000 := by
  unfold probability
  rw [amplitude_13]
  decide +kernel

/-- The basis probabilities at the same 5-cycle depend on the transposition. -/
theorem counterexample :
    probability 2 cycle 0 ≠ probability 2 cycle 1 := by
  rw [probability_12, probability_13]
  decide +kernel

theorem no_common_probability :
    ¬ ∃ p : Rat, ∀ s : Swap, probability 2 cycle s = p := by
  rintro ⟨p, h⟩
  exact counterexample ((h 0).trans (h 1).symm)

end EdgeWalk
