module


@[expose] public section

/- D23. Capture of U_1 by U_2 on an open chain with three occupied
   cargo slots per site. Lean 4.37.1, prelude only. -/
namespace Hot23

inductive Hue where | a | b | c
  deriving DecidableEq, BEq

structure Site where
  mobile : Hue
  binder : Hue

inductive Edge where | left | right
  deriving DecidableEq, BEq

def Edge.other : Edge → Edge
  | .left => .right
  | .right => .left

inductive Slot where | U | V | W
  deriving DecidableEq, BEq

-- The center is site 1. The two sides are 0 (left) and 2 (right).
-- Mark follows a single input wire, with no extra physical register.
inductive Mark where
  | center (slot : Slot)
  | side (edge : Edge) (slot : Slot)
  deriving DecidableEq, BEq

inductive Action where
  | blocked | birth | backBirth | merge | backMerge
  deriving DecidableEq, BEq

def contains (x y : Site) (z : Hue) : Bool :=
  x.mobile == z || x.binder == z || y.mobile == z || y.binder == z

-- x is the center, y is its partner. "back" means the forward birth
-- originates on the side. In a merger, the forward source is precisely
-- the endpoint whose mobile matches the opposite binder.
def action (x y : Site) : Action :=
  if x.mobile == y.mobile || x.binder == y.binder ||
      !(contains x y .a && contains x y .b && contains x y .c) then .blocked
  else if x.mobile == x.binder then .backBirth
  else if y.mobile == y.binder then .birth
  else if x.mobile == y.binder then .merge
  else .backMerge

-- Ordered source and target slots are (U,V,W,U,V,W).
-- Forward destinations (1,3,0,5,2,4), inverse (2,0,4,1,5,3).
def perm (inverse : Bool) : Bool → Slot → Bool × Slot :=
  if inverse then
    fun src slot => match src, slot with
    | true, .U => (true,.W)
    | true, .V => (true,.U)
    | true, .W => (false,.V)
    | false, .U => (true,.V)
    | false, .V => (false,.W)
    | false, .W => (false,.U)
  else
    fun src slot => match src, slot with
    | true, .U => (true,.V)
    | true, .V => (false,.U)
    | true, .W => (true,.U)
    | false, .U => (false,.W)
    | false, .V => (true,.W)
    | false, .W => (false,.V)

def transfer (e : Edge) (op : Action) (mark : Mark) : Mark :=
  let forward := op == .birth || op == .merge
  let inverse := op == .merge || op == .backMerge
  let send := fun isCenter s =>
    let dest := perm inverse (isCenter == forward) s
    if dest.1 == forward then Mark.center dest.2 else Mark.side e dest.2
  if op == .blocked then mark else
    match mark with
    | .center s => send true s
    | .side k s => if k == e then send false s else mark

structure Board where
  l : Site
  x : Site
  r : Site

def Board.partner (z : Board) : Edge → Site
  | .left => z.l
  | .right => z.r

def Board.swap (z : Board) : Edge → Board
  | .left => ⟨⟨z.x.mobile,z.l.binder⟩,⟨z.l.mobile,z.x.binder⟩,z.r⟩
  | .right => ⟨z.l,⟨z.r.mobile,z.x.binder⟩,⟨z.x.mobile,z.r.binder⟩⟩

structure State where
  z : Board
  e : Edge
  m : Mark

-- Reduced words on two edges necessarily alternate. A blocked edge
-- terminates the word. There is no transition through a blocked edge.
def advance : Option State → Option State
  | none => none
  | some ⟨z,e,m⟩ =>
    let op := action z.x (z.partner e)
    if op == .blocked then none
    else some ⟨z.swap e, e.other, transfer e op m⟩

def run (z : Board) (e : Edge) : Nat → Option State
  | 0 => some ⟨z,e,.center .U⟩
  | n+1 => advance (run z e n)

def hit : Option State → Bool
  | some ⟨_,_,.side .right .U⟩ => true
  | _ => false

def itinerary (z : Board) (e : Edge) : Bool :=
  e == .left && action z.x z.l == .birth && action (z.swap .left).x z.r == .birth

-- Binders (C,A,B), mobiles (C,B,B), all three letters distinct.
def word (z : Board) : Bool :=
  let C := z.l.binder
  let A := z.x.binder
  let B := z.r.binder
  C != A && A != B && C != B &&
    z.l.mobile == C && z.x.mobile == B && z.r.mobile == B

set_option synthInstance.maxSize 8192

abbrev Table (z : Board) (e : Edge) :=
  (run z e 5).isNone = true ∧
  hit (run z e 1) = false ∧
  hit (run z e 2) = itinerary z e ∧
  hit (run z e 3) = false ∧
  hit (run z e 4) = false ∧
  itinerary z e = (e == .left && word z)

set_option maxHeartbeats 12000000 in
theorem exhaustive (z : Board) (e : Edge) : Table z e := by
  cases z with | mk l x r =>
    cases l with | mk letterc d =>
      cases x with | mk lettera letterb =>
        cases r with | mk i j =>
          cases letterc <;> cases d <;> cases lettera <;> cases letterb <;> cases i <;>
            cases j <;> cases e <;> decide

#print axioms exhaustive

theorem fifth_impossible (z : Board) (e : Edge) : run z e 5 = none := by
  have h := (exhaustive z e).1
  cases hk : run z e 5 with
  | none => rfl
  | some s => rw [hk] at h; contradiction

theorem longer_impossible (z : Board) (e : Edge) (n : Nat) :
    run z e (5 + n) = none := by
  induction n with
  | zero => exact fifth_impossible z e
  | succ k ih =>
    change advance (run z e (5 + k)) = none
    rw [ih]
    rfl

theorem four_possible :
    (run ⟨⟨.a,.a⟩,⟨.b,.c⟩,⟨.c,.b⟩⟩ .left 4).isSome = true := by decide

theorem arrival_iff_births (z : Board) (e : Edge) (n : Nat) :
    hit (run z e n) = true ↔ n = 2 ∧ itinerary z e = true := by
  obtain ⟨_, h1,h2,h3,h4,_⟩ := exhaustive z e
  match n with
  | 0 => simp [run,hit]
  | 1 => simp [h1]
  | 2 => simp [h2]
  | 3 => simp [h3]
  | 4 => simp [h4]
  | k+5 =>
    rw [Nat.add_comm k 5, longer_impossible]
    simp [hit, Nat.add_comm 5 k]

theorem arrival_iff_word (z : Board) (e : Edge) (n : Nat) :
    hit (run z e n) = true ↔ n = 2 ∧ e = .left ∧ word z = true := by
  obtain ⟨_, _,_,_,_,hw⟩ := exhaustive z e
  rw [arrival_iff_births, hw]
  have hh : ((e == .left) = true) ↔ e = .left := by cases e <;> decide
  rw [Bool.and_eq_true,hh]

#print axioms fifth_impossible
#print axioms longer_impossible
#print axioms four_possible
#print axioms arrival_iff_births
#print axioms arrival_iff_word

def Action.reverse : Action → Action
  | .birth => .merge
  | .backBirth => .backMerge
  | .merge => .birth
  | .backMerge => .backBirth
  | .blocked => .blocked

theorem reverse_action (x y : Site) :
    action ⟨y.mobile,x.binder⟩ ⟨x.mobile,y.binder⟩ = (action x y).reverse := by
  cases x with | mk u v =>
    cases y with | mk i j =>
      cases u <;> cases v <;> cases i <;> cases j <;> rfl

theorem reverse_transfer (e : Edge) (op : Action) (m : Mark) :
    transfer e op.reverse (transfer e op m) = m := by
  cases m with
  | center s => cases s <;> cases e <;> cases op <;> rfl
  | side k s => cases k <;> cases s <;> cases e <;> cases op <;> rfl

-- A legal immediate backtrack restores the colors and the position
-- of every wire. This justifies deleting such pairs before testing.
theorem backtracking (z : Board) (e : Edge) (m : Mark)
    (h : action z.x (z.partner e) ≠ .blocked) :
    let w := z.swap e
    let op := action w.x (w.partner e)
    op ≠ .blocked ∧ w.swap e = z ∧
      transfer e op (transfer e (action z.x (z.partner e)) m) = m := by
  have hr : action (z.swap e).x ((z.swap e).partner e) =
      (action z.x (z.partner e)).reverse := by
    cases e
    · exact reverse_action z.x z.l
    · exact reverse_action z.x z.r
  dsimp only
  rw [hr]
  refine ⟨?_, ?_, reverse_transfer e _ m⟩
  · generalize action z.x (z.partner e) = op at *
    cases op <;> first | contradiction | decide
  · cases e <;> rfl

#print axioms reverse_action
#print axioms reverse_transfer
#print axioms backtracking

-- The successful words have no outward continuation at either end.
-- The two valid births and their legal reverse edges thus give the
-- entire three-state path, since each eligible swap changes a mobile.
theorem successful_endpoints (C A B : Hue) (h : C ≠ A ∧ A ≠ B ∧ C ≠ B) :
    let z : Board := ⟨⟨C,C⟩,⟨B,A⟩,⟨B,B⟩⟩
    word z = true ∧
    (run z .right 1).isNone = true ∧
    hit (run z .left 2) = true ∧
    (run z .left 3).isNone = true := by
  revert h
  cases C <;> cases A <;> cases B <;> decide

#print axioms successful_endpoints

end Hot23
