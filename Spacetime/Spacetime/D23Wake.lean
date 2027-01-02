module


@[expose] public section

/- Honeycomb D23. Exact three-letter local law, its reversible payload action,
   the line neighbor constraint, and local counts for the branching drift.
   No network-level stochastic, spectral or quantum-channel theorem is assumed.
   Standalone Lean 4.37.1, with only the ordinary Lean prelude. -/
namespace Wake23

set_option synthInstance.maxSize 4096

inductive Hue where
  | red | green | blue
  deriving DecidableEq, Repr

structure Site where
  mobile : Hue
  binder : Hue
  deriving DecidableEq, Repr

def dormant (z : Hue) : Site := ⟨z,z⟩
abbrev active (x : Site) := x.mobile ≠ x.binder

def missing : Hue → Hue → Hue
  | .red, .green | .green, .red => .blue
  | .green, .blue | .blue, .green => .red
  | .blue, .red | .red, .blue => .green
  | z, _ => z

abbrev present (x y : Site) (h : Hue) :=
  x.mobile = h ∨ x.binder = h ∨ y.mobile = h ∨ y.binder = h

abbrev allThree (x y : Site) := present x y .red ∧ present x y .green ∧ present x y .blue

theorem palette (x y : Site) : allThree x y ↔ ∀ h, present x y h := by
  constructor
  · intro h z
    cases z
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro h
    exact ⟨h .red, h .green, h .blue⟩

abbrev eligible (x y : Site) :=
  x.mobile ≠ y.mobile ∧ x.binder ≠ y.binder ∧ allThree x y

abbrev points (x y : Site) := active x ∧ missing x.mobile x.binder = y.binder
abbrev birth (x y : Site) := eligible x y ∧ active x ∧ ¬ active y
-- merger x y undoes a birth from x into y. In the reverse move y points to x.
abbrev merger (x y : Site) := active x ∧ active y ∧ points y x ∧ ¬ points x y

def receive (x y : Site) : Site := ⟨y.mobile,x.binder⟩

def contact (x y : Site) : Site × Site :=
  if eligible x y then (receive x y,receive y x) else (x,y)

theorem exactly_one_arrow (x y : Site) :
    eligible x y ↔ (points x y ∧ ¬ points y x) ∨ (points y x ∧ ¬ points x y) := by
  cases x with | mk a b =>
    cases y with | mk c d =>
      cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem four_cases (x y : Site) :
    eligible x y ↔ birth x y ∨ birth y x ∨ merger x y ∨ merger y x := by
  cases x with | mk a b =>
    cases y with | mk c d =>
      cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem involution (x y : Site) :
    contact (contact x y).1 (contact x y).2 = (x,y) := by
  cases x with | mk a b =>
    cases y with | mk c d =>
      cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem birth_to_merger (x y : Site) :
    birth x y ↔ merger (contact x y).1 (contact x y).2 := by
  cases x with | mk a b =>
    cases y with | mk c d =>
      cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem unique_target (x : Site) (z : Hue) :
    birth x (dormant z) ↔ active x ∧ z = missing x.mobile x.binder := by
  cases x with | mk a b =>
    cases a <;> cases b <;> cases z <;> decide

-- If AB + CC fires, CB can next wake only AA, and AC can next wake only BB.
theorem next_hues (x y : Site) (h : birth x y) (z : Hue) :
    (birth (contact x y).1 (dormant z) ↔ z = x.mobile) ∧
    (birth (contact x y).2 (dormant z) ↔ z = x.binder) := by
  have aux : birth x y →
      missing (receive x y).mobile (receive x y).binder = x.mobile ∧
      missing (receive y x).mobile (receive y x).binder = x.binder := by
    cases x with | mk a b =>
      cases y with | mk c d =>
        cases a <;> cases b <;> cases c <;> cases d <;> decide
  have hm := (birth_to_merger x y).mp h
  have hc : contact x y = (receive x y,receive y x) := ite_eq_left h.1
  rw [hc] at hm ⊢
  rw [unique_target, unique_target, (aux h).1, (aux h).2]
  exact ⟨and_iff_right hm.1, and_iff_right hm.2.1⟩

-- A counted internal edge is active at both ends and has at least one arrow.
def bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0

theorem edge_balance (x y : Site) :
    bit (birth x y ∨ birth y x) +
      2 * bit (active x ∧ active y ∧ (points x y ∨ points y x)) =
    bit (points x y) + bit (points y x) + bit (merger x y ∨ merger y x) := by
  cases x with | mk a b =>
    cases y with | mk c d =>
      cases a <;> cases b <;> cases c <;> cases d <;> decide

abbrev covered (b l r m : Hue) :=
  m ≠ b → birth ⟨m,b⟩ (dormant l) ∨ birth ⟨m,b⟩ (dormant r)

theorem line_neighbors (b l r : Hue) :
    (∀ m, covered b l r m) ↔ l ≠ b ∧ r ≠ b ∧ l ≠ r := by
  have aux : (∀ m, covered b l r m) ↔
      covered b l r .red ∧ covered b l r .green ∧ covered b l r .blue := by
    constructor
    · intro h
      exact ⟨h .red, h .green, h .blue⟩
    · intro h m
      cases m
      · exact h.1
      · exact h.2.1
      · exact h.2.2
  rw [aux]
  cases b <;> cases l <;> cases r <;> decide

theorem line_period_three (f : Nat → Hue)
    (h : ∀ n m, covered (f (n+1)) (f n) (f (n+2)) m) (n : Nat) :
    f (n+3) = f n := by
  have aux (a b c d : Hue) :
      (a ≠ b ∧ c ≠ b ∧ a ≠ c) → (b ≠ c ∧ d ≠ c ∧ b ≠ d) → d = a := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact aux _ _ _ _ ((line_neighbors _ _ _).mp (h n))
    ((line_neighbors _ _ _).mp (h (n+1)))

-- The P wire exchanges with the mobile. U,V are two additional jobs
-- in each body. α can be any slot-label type. Equality of label maps
-- checks a wiring permutation, without formalizing Hilbert spaces.
inductive Move where
  | still | birthLR | birthRL | mergeLR | mergeRL
  deriving DecidableEq, Repr

def operation (x y : Site) : Move :=
  if birth x y then .birthLR
  else if birth y x then .birthRL
  else if merger x y then .mergeLR
  else if merger y x then .mergeRL
  else .still

def Move.inverse : Move → Move
  | .birthLR => .mergeLR
  | .birthRL => .mergeRL
  | .mergeLR => .birthLR
  | .mergeRL => .birthRL
  | .still => .still

theorem opposite (x y : Site) :
    operation (contact x y).1 (contact x y).2 = (operation x y).inverse := by
  cases x with | mk a b =>
    cases y with | mk c d =>
      cases a <;> cases b <;> cases c <;> cases d <;> decide

universe u
structure Jobs (α : Type u) where
  P : α
  U : α
  V : α

variable {α : Type u}

def Move.run (op : Move) (p q : Jobs α) : Jobs α × Jobs α :=
  match op with
  | .still => (p,q)
  | .birthLR => (⟨q.P,q.U,p.U⟩, ⟨p.P,p.V,q.V⟩)
  | .birthRL => (⟨q.P,q.V,p.V⟩, ⟨p.P,p.U,q.U⟩)
  | .mergeLR => (⟨q.P,p.V,q.U⟩, ⟨p.P,p.U,q.V⟩)
  | .mergeRL => (⟨q.P,q.U,p.V⟩, ⟨p.P,q.V,p.U⟩)

theorem reverse_jobs (op : Move) (p q : Jobs α) :
    op.inverse.run (op.run p q).1 (op.run p q).2 = (p,q) := by
  cases op <;> rfl

def service (x y : Site) (p q : Jobs α) : Jobs α × Jobs α :=
  (operation x y).run p q

theorem undo_service (x y : Site) (p q : Jobs α) :
    service (contact x y).1 (contact x y).2
      (service x y p q).1 (service x y p q).2 = (p,q) := by
  unfold service
  rw [opposite]
  exact reverse_jobs _ p q

theorem birth_jobs (x y : Site) (p q : Jobs α) (h : birth x y) :
    service x y p q =
    (⟨q.P,q.U,p.U⟩, ⟨p.P,p.V,q.V⟩) := by
  have hop : operation x y = .birthLR := ite_eq_left h
  unfold service
  rw [hop]
  rfl

-- The source fires a second time at precisely the dormant hue it used to carry.
-- The target receives U of the original source and P of the original neighbor.
theorem two_births (x y : Site) (h : birth x y) (p q r : Jobs α) :
    birth (contact x y).1 (dormant x.mobile) ∧
    (service (contact x y).1 (dormant x.mobile) (service x y p q).1 r).2 =
      ⟨q.P,p.U,r.V⟩ := by
  have h' := (next_hues x y h x.mobile).1.mpr rfl
  refine ⟨h', ?_⟩
  rw [birth_jobs _ _ _ _ h', birth_jobs _ _ _ _ h]

-- The other new body can independently fire toward the other hue.
theorem sibling_birth (x y : Site) (h : birth x y) (p q s : Jobs α) :
    birth (contact x y).2 (dormant x.binder) ∧
    (service (contact x y).2 (dormant x.binder) (service x y p q).2 s).2 =
      ⟨p.P,q.V,s.V⟩ := by
  have h' := (next_hues x y h x.binder).2.mpr rfl
  refine ⟨h', ?_⟩
  rw [birth_jobs _ _ _ _ h', birth_jobs _ _ _ _ h]

-- There is no left/right priority in the unordered edge law.
theorem order_independent (x y : Site) (p q : Jobs α) :
    service y x q p = (service x y p q).swap := by
  cases x with | mk a b =>
    cases y with | mk c d =>
      cases a <;> cases b <;> cases c <;> cases d <;> rfl

-- The five-site window of the line has binders a,c,b,a,c.
-- At each phase the middle two adjacent edges are tested, along with
-- the two boundary edges. All sites farther away are dormant.
def gates (l y x z r : Site) : Bool × Bool × Bool × Bool :=
  (decide (eligible l y), decide (eligible y x), decide (eligible x z),
    decide (eligible z r))

theorem dormant_neighbors (a b : Hue) : ¬ eligible (dormant a) (dormant b) := by
  cases a <;> cases b <;> decide

theorem three_state_window (a b c : Hue)
    (h : a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    gates (dormant a) (dormant c) ⟨a,b⟩ (dormant a) (dormant c) =
      (false,true,false,false) ∧
    contact ⟨a,b⟩ (dormant c) = (⟨c,b⟩,⟨a,c⟩) ∧
    gates (dormant a) ⟨a,c⟩ ⟨c,b⟩ (dormant a) (dormant c) =
      (false,true,true,false) ∧
    contact ⟨c,b⟩ (dormant a) = (⟨a,b⟩,⟨c,a⟩) ∧
    gates (dormant a) ⟨a,c⟩ ⟨a,b⟩ ⟨c,a⟩ (dormant c) =
      (false,false,true,false) := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

#print axioms palette
#print axioms exactly_one_arrow
#print axioms four_cases
#print axioms involution
#print axioms birth_to_merger
#print axioms unique_target
#print axioms next_hues
#print axioms edge_balance
#print axioms line_neighbors
#print axioms line_period_three
#print axioms opposite
#print axioms reverse_jobs
#print axioms undo_service
#print axioms birth_jobs
#print axioms two_births
#print axioms sibling_birth
#print axioms order_independent
#print axioms dormant_neighbors
#print axioms three_state_window
end Wake23
