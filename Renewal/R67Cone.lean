module

public import Std

@[expose] public section

/-!
Recursion LXVII.  Algebra of the two speeds and the unprimed edge.
No installed algebra library is required.  The record below lists the
ordinary coefficient laws actually used.  There is no assumption about
speeds, graphs, occupations, or the existence of a dark word in that record.
-/

namespace R67

universe u v w

/-- A commutative domain of characteristic different from two suffices.
Only these instances of its laws are used. -/
structure ConeLaws (R : Type u) [Zero R] [Add R] [Sub R] [Mul R] [Pow R Nat] : Prop where
  addComm : ∀ x y : R, x + y = y + x
  addAssoc : ∀ x y z : R, x + y + z = x + (y + z)
  addZero : ∀ x : R, x + 0 = x
  addCancel : ∀ x y z : R, x + z = y + z → x = y
  subAdd : ∀ x y : R, x - y + y = x
  mulComm : ∀ x y : R, x * y = y * x
  mulAdd : ∀ x y z : R, x * (y + z) = x * y + x * z
  mulZero : ∀ x : R, x * 0 = 0
  mulZeroCases : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0
  doubleCancel : ∀ x : R, x + x = 0 → x = 0
  powTwo : ∀ x : R, x ^ (2 : Nat) = x * x

variable {R : Type u} [Zero R] [Add R] [Sub R] [Mul R] [Pow R Nat]

namespace ConeLaws

variable (L : ConeLaws R)
include L

theorem subEq (x y z : R) : x - y = z ↔ x = z + y := by
  constructor
  · intro a
    rw [← a, L.subAdd]
  · intro a
    exact L.addCancel _ _ y ((L.subAdd x y).trans a)

theorem subZero (x y : R) : x - y = 0 ↔ x = y := by
  rw [L.subEq, L.addComm 0, L.addZero]

theorem mulSub (x y z : R) : x * (y - z) = x * y - x * z := by
  symm
  rw [L.subEq, ← L.mulAdd, L.subAdd]

theorem mulZeroIff (x y : R) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  refine ⟨L.mulZeroCases x y, ?_⟩
  rintro (rfl | rfl)
  · rw [L.mulComm, L.mulZero]
  · exact L.mulZero _

theorem doubleZero (x : R) : x + x = 0 ↔ x = 0 := by
  refine ⟨L.doubleCancel x, ?_⟩
  intro e
  rw [e, L.addZero]

theorem plusMinusSum (x y : R) : (x + y) + (x - y) = x + x := by
  rw [L.addAssoc, L.addComm y, L.subAdd]

theorem plusMinusDiff (x y : R) : (x + y) - (x - y) = y + y := by
  rw [L.subEq, L.addAssoc y, L.addComm y (x - y), L.subAdd, L.addComm x]

theorem squareDiff (x y : R) :
    x ^ (2 : Nat) - y ^ (2 : Nat) = (x + y) * (x - y) := by
  rw [L.powTwo, L.powTwo, L.mulSub, L.mulComm (x+y) x, L.mulComm (x+y) y,
      L.mulAdd, L.mulAdd, L.mulComm y x, L.addComm (x*y) (y*y)]
  apply L.addCancel _ _ (y*y + x*y)
  rw [L.subAdd, ← L.addAssoc, L.subAdd]

end ConeLaws

/-- Equality of the squared speeds after dividing off the common positive
geometric prefactor. Neither speed is assumed to be nonzero. -/
theorem single_cone_iff (L : ConeLaws R) (J h : R) :
    (J + h) ^ (2 : Nat) = (J - h) ^ (2 : Nat) ↔ J * h = 0 := by
  rw [← L.subZero, L.squareDiff, L.plusMinusSum, L.plusMinusDiff,
      L.mulZeroIff, L.doubleZero, L.doubleZero, L.mulZeroIff J h]

theorem single_cone_branches (L : ConeLaws R) (J h : R) :
    (J + h) ^ (2 : Nat) = (J - h) ^ (2 : Nat) ↔ J = 0 ∨ h = 0 :=
  (single_cone_iff L J h).trans (L.mulZeroIff J h)

/-- The doubled local coefficient after factoring out the common phase.
With Z = -iXY, the YY contribution is -z_i z_j times the XX action on
a sign word. The xor bit records a sign difference. -/
def pairedEdge (J h : R) (x y : Bool) : R :=
  if xor x y then (J + h) + (J - h) else (J + h) - (J - h)

theorem paired_edge_coefficient (L : ConeLaws R) (J h : R) (x y : Bool) :
    pairedEdge J h x y = if x = y then h + h else J + J := by
  cases x <;> cases y <;> simp [pairedEdge, L.plusMinusSum, L.plusMinusDiff]

theorem straight_creation (L : ConeLaws R) (J h : R) (x : Bool) :
    pairedEdge J h x x ≠ 0 ↔ h ≠ 0 := by
  simp only [paired_edge_coefficient L, ite_true, ne_eq, L.doubleZero]

/-- Creation out of the straight word rules out the zero-speed intersection
as well as the pure exchange branch. -/
theorem cone_with_creation_iff (L : ConeLaws R) (J h : R) (x : Bool) :
    ((J + h) ^ (2 : Nat) = (J - h) ^ (2 : Nat) ∧ pairedEdge J h x x ≠ 0) ↔
      J = 0 ∧ h ≠ 0 := by
  rw [single_cone_branches L, straight_creation L]
  constructor
  · rintro ⟨a | b, e⟩
    · exact ⟨a, e⟩
    · exact (e b).elim
  · rintro ⟨a, e⟩
    exact ⟨Or.inl a, e⟩

theorem pair_dark_iff (L : ConeLaws R) (h : R) (active : h ≠ 0) (x y : Bool) :
    pairedEdge 0 h x y = 0 ↔ x ≠ y := by
  rw [paired_edge_coefficient L]
  by_cases eq : x = y
  · rw [ite_eq_left eq, L.doubleZero]
    exact iff_of_false active (fun n => n eq)
  · rw [ite_eq_right eq, L.addZero]
    exact iff_of_true rfl eq

variable {V : Type v}

/-- The coloring can be supplied by the two sides of a bipartite contact.
The bit selects which side is occupied. -/
def staggered (color : V → Bool) (bit : Bool) : V → Bool :=
  fun i => xor (color i) bit

def oppositeOn (color : V → Bool) (edges : List (V × V)) : Prop :=
  ∀ e ∈ edges, color e.1 ≠ color e.2

/-- Vanishing for each edge separately, independently of interference. -/
def edgewiseDark (J h : R) (word : V → Bool) (edges : List (V × V)) : Prop :=
  ∀ e ∈ edges, pairedEdge J h (word e.1) (word e.2) = 0

theorem staggered_opposite (x y bit : Bool) (ne : x ≠ y) :
    xor x bit ≠ xor y bit := by
  cases bit <;> cases x <;> cases y <;> simp_all

theorem staggered_dark (L : ConeLaws R) (h : R) (color : V → Bool)
    (edges : List (V × V)) (ok : oppositeOn color edges) (bit : Bool) :
    edgewiseDark 0 h (staggered color bit) edges := by
  intro e mem
  have ne : staggered color bit e.1 ≠ staggered color bit e.2 :=
    staggered_opposite _ _ _ (ok e mem)
  rw [paired_edge_coefficient L, ite_eq_right ne, L.addZero]

/-- For a nonempty bipartite graph, that same word is dark on every
edge exactly when the exchange term vanishes. -/
theorem staggered_dark_converse (L : ConeLaws R) (J h : R) (color : V → Bool)
    (edges : List (V × V)) (ok : oppositeOn color edges) (bit : Bool)
    (present : ∃ e, e ∈ edges) :
    edgewiseDark J h (staggered color bit) edges ↔ J = 0 := by
  constructor
  · intro d
    obtain ⟨e, mem⟩ := present
    have ne : staggered color bit e.1 ≠ staggered color bit e.2 :=
      staggered_opposite _ _ _ (ok e mem)
    have a := d e mem
    rw [paired_edge_coefficient L, ite_eq_right ne, L.doubleZero] at a
    exact a
  · intro eq
    rw [eq]
    exact staggered_dark L h color edges ok bit

/-- One output coefficient of a sum of edge actions on a product input.
The weight may include the Jordan-Wigner phase, a contact multiplicity,
and the component of the flipped word on the chosen output. -/
def edgeColumn (J h : R) (word : V → Bool) (weight : V × V → R) :
    List (V × V) → R
  | [] => 0
  | e :: rest =>
    weight e * pairedEdge J h (word e.1) (word e.2) +
      edgeColumn J h word weight rest

theorem edgewise_dark_column (L : ConeLaws R) (J h : R) (word : V → Bool)
    (weight : V × V → R) (edges : List (V × V)) (d : edgewiseDark J h word edges) :
    edgeColumn J h word weight edges = 0 := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have a := d e (by simp)
    have b : edgewiseDark J h word es := fun f m => d f (List.mem_cons_of_mem _ m)
    rw [edgeColumn, a, L.mulZero, ih b, L.addZero]

/-- Every graph in the family admits the very same two dark words. In
particular changing a matching or omitting edges does not spoil the law
as long as the sides of each actual contact remain opposite. -/
theorem common_staggered_dark {I : Type w} (L : ConeLaws R) (h : R)
    (color : V → Bool) (family : I → List (V × V))
    (ok : ∀ i, oppositeOn color (family i)) (bit : Bool) :
    ∀ (i : I) (weight : V × V → R),
      edgeColumn 0 h (staggered color bit) weight (family i) = 0 := by
  intro i weight
  exact edgewise_dark_column L 0 h _ weight _ (staggered_dark L h color _ (ok i) bit)

theorem common_dark_from_cone {I : Type w} (L : ConeLaws R) (J h : R)
    (same : (J + h) ^ (2 : Nat) = (J - h) ^ (2 : Nat))
    (create : pairedEdge J h false false ≠ 0)
    (color : V → Bool) (family : I → List (V × V))
    (ok : ∀ i, oppositeOn color (family i)) (bit : Bool) :
    ∀ (i : I) (weight : V × V → R),
      edgeColumn J h (staggered color bit) weight (family i) = 0 := by
  have eq := ((cone_with_creation_iff L J h false).mp ⟨same, create⟩).1
  rw [eq]
  exact common_staggered_dark L h color family ok bit

/-- Connectivity can hold across the family even when a single member
has isolated sites. Paths may use either orientation of a listed edge. -/
inductive ContactPath {I : Type w} (family : I → List (V × V)) (root : V) : V → Prop where
  | start : ContactPath family root root
  | step {x y : V} (i : I) (past : ContactPath family root x)
      (edge : (x,y) ∈ family i ∨ (y,x) ∈ family i) : ContactPath family root y

theorem parity_along_edge (a b c d : Bool) (ab : a ≠ b) (cd : c ≠ d) :
    xor a c = xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem path_parity {I : Type w} (color word : V → Bool)
    (family : I → List (V × V)) (ok : ∀ i, oppositeOn color (family i))
    (valid : ∀ i, oppositeOn word (family i)) {root v : V}
    (path : ContactPath family root v) :
    xor (color root) (word root) = xor (color v) (word v) := by
  induction path with
  | start => rfl
  | @step x y i _ edge ih =>
    apply ih.trans
    rcases edge with a | a
    · exact parity_along_edge _ _ _ _ (ok i (x,y) a) (valid i (x,y) a)
    · exact (parity_along_edge _ _ _ _ (ok i (y,x) a) (valid i (y,x) a)).symm

/-- If the union graph is connected and pair conversion is active, the
two staggered words exhaust the common edgewise-dark product words. -/
theorem connected_dark_iff {I : Type w} (L : ConeLaws R) (h : R) (active : h ≠ 0)
    (color word : V → Bool) (family : I → List (V × V))
    (ok : ∀ i, oppositeOn color (family i)) (root : V)
    (conn : ∀ v, ContactPath family root v) :
    (∀ i, edgewiseDark 0 h word (family i)) ↔
      ∃ bit : Bool, ∀ v, word v = staggered color bit v := by
  constructor
  · intro d
    have valid : ∀ i, oppositeOn word (family i) := by
      intro i e mem
      exact (pair_dark_iff L h active _ _).mp (d i e mem)
    refine ⟨xor (color root) (word root), ?_⟩
    intro v
    rw [staggered, path_parity color word family ok valid (conn v)]
    cases color v <;> cases word v <;> rfl
  · rintro ⟨bit, all⟩ i e mem
    rw [all e.1, all e.2]
    exact staggered_dark L h color _ (ok i) bit e mem

/-- A concrete nontrivial model of all hypotheses inside Std. -/
theorem integer_cone_laws : ConeLaws Int where
  addComm := Int.add_comm
  addAssoc := Int.add_assoc
  addZero := Int.add_zero
  addCancel := by intros; omega
  subAdd := Int.sub_add_cancel
  mulComm := Int.mul_comm
  mulAdd := Int.mul_add
  mulZero := Int.mul_zero
  mulZeroCases := fun _ _ e => Int.mul_eq_zero.mp e
  doubleCancel := by intros; omega
  powTwo := by
    intro x
    rw [Int.pow_succ x 1, Int.pow_succ x 0, Int.pow_zero, Int.one_mul]

end R67
