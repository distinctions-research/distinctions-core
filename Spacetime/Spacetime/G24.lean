module

public import Std

@[expose] public section

/-!
Half-line wall graph and the visible interval. A wall coordinate can be zero.
A physical site with index j is occupied exactly for x < j ≤ y.
This is a discrete support calculation. No assertions about amplitudes or ages.
-/
namespace G24

inductive Cell
  | empty
  | singleton
  | mark (s : Bool)
  deriving DecidableEq

def Inside (x y j : Nat) : Prop := x < j ∧ j ≤ y
instance (x y j : Nat) : Decidable (Inside x y j) := by unfold Inside; infer_instance

def cell (x y : Nat) (s : Bool) (j : Nat) : Cell :=
  if Inside x y j then
    if y = x + 1 then Cell.singleton else Cell.mark s
  else Cell.empty

/-- Precisely one wall moves one site. -/
def UnitStep (x y u v : Nat) : Prop :=
  (x = u ∧ (y+1 = v ∨ v+1 = y)) ∨ (y = v ∧ (x+1 = u ∨ u+1 = x))

def Ordinary (x y u v : Nat) := x < y ∧ u < v ∧ UnitStep x y u v

def Separated (x y u v : Nat) :=
  x+2 ≤ y ∧ u+2 ≤ v ∧ UnitStep x y u v

/-- Decrementing the right wall gives a bijection of vertices. -/
theorem shift_vertex (x y : Nat) : x+2 ≤ y ↔ x < y-1 := by omega

theorem inverse_forward (x y : Nat) (h : x+2 ≤ y) : (x, y-1+1) = (x,y) := by
  simp
  omega

theorem forward_inverse (x y : Nat) : (x, y+1-1) = (x,y) := by simp

/-- This is the restricted graph isomorphism, including the boundary at zero. -/
theorem shift_edges (x y u v : Nat) :
    Separated x y u v ↔ Ordinary x (y-1) u (v-1) := by
  unfold Separated Ordinary UnitStep
  omega

theorem unshift_edges (x y u v : Nat) :
    Ordinary x y u v ↔ Separated x (y+1) u (v+1) := by
  unfold Separated Ordinary UnitStep
  omega

/-- At unit gap even the full configuration does not distinguish the sign. -/
theorem singleton_blind (x : Nat) (s t : Bool) :
    cell x (x+1) s = cell x (x+1) t := by
  funext j
  simp [cell]

theorem read_iff (x y j : Nat) (s t : Bool) :
    cell x y s j = Cell.mark t ↔ Inside x y j ∧ x+2 ≤ y ∧ s = t := by
  by_cases h : Inside x y j
  · by_cases eq : y = x+1
    · subst y
      simp [cell,h]
    · have h2 : x+2 ≤ y := by unfold Inside at h; omega
      simp [cell,h,eq,h2]
  · simp [cell,h]

theorem disjoint_agreement (x y i j : Nat) (s : Bool)
    (hi : Inside x y i) (hj : Inside x y j) (hne : i ≠ j) :
    cell x y s i = Cell.mark s ∧ cell x y s j = Cell.mark s := by
  simp only [read_iff, and_true]
  unfold Inside at *
  omega

theorem nonempty_readers_agree (x y : Nat) (s a b : Bool)
    (A B : Nat → Prop)
    (ha : ∃ i, A i) (hb : ∃ j, B j)
    (left : ∀ i, A i → cell x y s i = Cell.mark a)
    (right : ∀ j, B j → cell x y s j = Cell.mark b) : a = b := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact ((read_iff _ _ _ _ _).mp (left i hi)).2.2.symm.trans
    ((read_iff _ _ _ _ _).mp (right j hj)).2.2

theorem cleared (x y u v j : Nat) (s : Bool) (old : Inside x y j) (past : y ≤ u) :
    cell u v s j = Cell.empty := by
  have h : ¬Inside u v j := by unfold Inside at *; omega
  simp [cell,h]

/-- Construct two disjoint blocks of n readers whenever the interval fits them. -/
theorem two_blocks (x y n : Nat) (s : Bool) (hn : 0 < n) (fits : x+2*n ≤ y) :
    (∀ j, Inside x (x+n) j → cell x y s j = Cell.mark s) ∧
    (∀ j, Inside (x+n) (x+2*n) j → cell x y s j = Cell.mark s) ∧
    (∀ j, Inside x (x+n) j → ¬Inside (x+n) (x+2*n) j) := by
  constructor
  · intro j hj
    simp only [read_iff, and_true]
    unfold Inside at *
    omega
  constructor
  · intro j hj
    simp only [read_iff, and_true]
    unfold Inside at *
    omega
  · unfold Inside
    omega

/-- Both alternatives appear immediately after a singleton can expand. -/
theorem from_singleton (x u v : Nat) :
    Ordinary x (x+1) u v ↔ (u = x ∧ v = x+2) ∨ (u+1 = x ∧ v = x+1) := by
  unfold Ordinary UnitStep
  omega

/-- One separated step changes membership at exactly one site. -/
theorem one_site (x y u v : Nat) (e : Separated x y u v) :
    ∃ j, (¬ (Inside x y j ↔ Inside u v j)) ∧
      ∀ i, ¬(Inside x y i ↔ Inside u v i) → i = j := by
  unfold Separated UnitStep at e
  unfold Inside
  rcases e with ⟨_,_,(⟨_,h|h⟩|⟨_,h|h⟩)⟩
  · exact ⟨v, by omega, by intro i h; omega⟩
  · exact ⟨y, by omega, by intro i h; omega⟩
  · exact ⟨u, by omega, by intro i h; omega⟩
  · exact ⟨x, by omega, by intro i h; omega⟩

/-- The sign argument for a singleton is immaterial by singleton_blind.
    Away from singleton contact the support rule keeps its sign. -/
def Allowed (x y : Nat) (s : Bool) (u v : Nat) (t : Bool) :=
  Ordinary x y u v ∧ (y = x+1 ∨ v = u+1 ∨ s = t)

theorem sign_change_requires_contact (x y u v : Nat) (s t : Bool)
    (h : Allowed x y s u v t) (distinct : s ≠ t) :
    (y = x+1 ∧ v = u+2) ∨ (y = x+2 ∧ v = u+1) := by
  rcases h with ⟨step,h|h|h⟩
  · unfold Ordinary UnitStep at step
    omega
  · unfold Ordinary UnitStep at step
    omega
  · exact False.elim (distinct h)

inductive Walk : Nat → Nat → Nat → Nat → Nat → Prop where
  | start (x y : Nat) (h : x < y) : Walk x y x y 0
  | more {x y i j u v n : Nat} :
      Walk x y i j n → Ordinary i j u v → Walk x y u v (n+1)

theorem displacement {x y u v n : Nat} (h : Walk x y u v n) :
    u+v ≤ x+y+n := by
  induction h with
  | start => omega
  | more _ e ih =>
    unfold Ordinary UnitStep at e
    omega

theorem expand_right (m : Nat) : Walk 0 1 0 (m+1) m := by
  induction m with
  | zero => exact .start _ _ (by decide)
  | succ m ih =>
    exact .more ih (by unfold Ordinary UnitStep; omega)

theorem attain (x y : Nat) (h : x < y) : Walk 0 1 x y (y-1+x) := by
  induction x with
  | zero =>
    have w := expand_right (y-1)
    have same : y-1+1 = y := by omega
    rw [same] at w
    exact w
  | succ x ih =>
    exact .more (ih (by omega)) (by unfold Ordinary UnitStep; omega)

/-- To clear the first m sites and support two disjoint n-site reads to
    their right takes at least 2m + 2n - 1 wall steps. It is attainable. -/
theorem first_read (m n : Nat) (hn : 0 < n) :
    Walk 0 1 m (m+2*n) (2*m+2*n-1) ∧
    ∀ x y k, Walk 0 1 x y k → m ≤ x → x+2*n ≤ y → 2*m+2*n-1 ≤ k := by
  constructor
  · have w := attain m (m+2*n) (by omega)
    have e : m+2*n-1+m = 2*m+2*n-1 := by omega
    rw [e] at w
    exact w
  · intro x y k h _ _
    have := displacement h
    omega

/-- Four consecutive physical sites, allowing the fixed empty site zero. -/
def block (x y : Nat) (s : Bool) (j : Nat) :=
  (cell x y s j, cell x y s (j+1), cell x y s (j+2), cell x y s (j+3))

open Cell

theorem grow_right_pair (x : Nat) (s t : Bool) :
    block x (x+1) s x = (empty,singleton,empty,empty) ∧
    block x (x+2) t x = (empty,mark t,mark t,empty) := by
  simp [block,cell,Inside]

theorem grow_left_pair (x : Nat) (s t : Bool) :
    block (x+1) (x+2) s x = (empty,empty,singleton,empty) ∧
    block x (x+2) t x = (empty,mark t,mark t,empty) := by
  simp [block,cell,Inside]

theorem grow_right_long (x y : Nat) (s : Bool) (h : x+2 ≤ y) :
    block x y s (y-1) = (mark s,mark s,empty,empty) ∧
    block x (y+1) s (y-1) = (mark s,mark s,mark s,empty) := by
  simp only [block, cell, Inside]
  repeat' first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
  simp

theorem grow_left_long (x y : Nat) (s : Bool) (h : x+3 ≤ y) :
    block (x+1) y s x = (empty,empty,mark s,mark s) ∧
    block x y s x = (empty,mark s,mark s,mark s) := by
  simp only [block, cell, Inside]
  repeat' first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
  simp

theorem mark_step_iff (x y u v : Nat) (s t : Bool)
    (left : x+2 ≤ y) (right : u+2 ≤ v) :
    Allowed x y s u v t ↔ Ordinary x (y-1) u (v-1) ∧ s = t := by
  rw [← shift_edges]
  have h : y ≠ x+1 := by omega
  have k : v ≠ u+1 := by omega
  simp [Allowed, Ordinary, Separated, left, right, h, k,
    show x < y by omega, show u < v by omega]

#print axioms shift_vertex
#print axioms inverse_forward
#print axioms forward_inverse
#print axioms shift_edges
#print axioms unshift_edges
#print axioms singleton_blind
#print axioms read_iff
#print axioms disjoint_agreement
#print axioms nonempty_readers_agree
#print axioms cleared
#print axioms two_blocks
#print axioms from_singleton
#print axioms one_site
#print axioms sign_change_requires_contact
#print axioms displacement
#print axioms expand_right
#print axioms attain
#print axioms first_read
#print axioms grow_right_pair
#print axioms grow_left_pair
#print axioms grow_right_long
#print axioms grow_left_long
#print axioms mark_step_iff
end G24
