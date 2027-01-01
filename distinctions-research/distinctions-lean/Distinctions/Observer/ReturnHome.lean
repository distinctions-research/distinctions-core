module

public import Std

@[expose] public section

/-!
# A closed, fixed-state two-ray rule

The statements are deterministic. No probability law on the words is required.
The old arm dynamics and the late activation process are outside this model.
Here the incoming state at (i,j) consists of the two previous outputs on
the two rays. The depth parameter n below counts the strictly interior origins,
so j = i + n + 1. Index zero is allowed.
-/
namespace Distinctions.Observer.ReturnHome

abbrev Word := Bool × Bool
abbrev Ray := Word × Word
abbrev State := Ray × Ray

def zero : Word := (false, false)
def add (x y : Word) : Word := (x.1 ^^ y.1, x.2 ^^ y.2)
def S (x : Word) : Word := (x.2, x.1)

local infixl:65 " ⊞ " => add

@[simp] theorem S_zero : S zero = zero := rfl
@[simp] theorem S_twice (x : Word) : S (S x) = x := rfl
theorem S_add (x y : Word) : S (x ⊞ y) = S x ⊞ S y := rfl

@[simp] theorem zero_add (x : Word) : zero ⊞ x = x := by
  exact Prod.ext (Bool.false_xor _) (Bool.false_xor _)
@[simp] theorem add_zero (x : Word) : x ⊞ zero = x := by
  exact Prod.ext (Bool.xor_false _) (Bool.xor_false _)
theorem add_assoc (x y z : Word) : (x ⊞ y) ⊞ z = x ⊞ (y ⊞ z) := by
  exact Prod.ext (Bool.xor_assoc _ _ _) (Bool.xor_assoc _ _ _)
theorem add_comm (x y : Word) : x ⊞ y = y ⊞ x := by
  exact Prod.ext (Bool.xor_comm _ _) (Bool.xor_comm _ _)
@[simp] theorem add_self (x : Word) : x ⊞ x = zero := by
  exact Prod.ext (Bool.xor_self _) (Bool.xor_self _)
@[simp] theorem cancel (x y : Word) : x ⊞ (x ⊞ y) = y := by
  rw [← add_assoc, add_self, zero_add]
@[simp] theorem cancel_right (x y : Word) : (x ⊞ y) ⊞ x = y := by
  rw [add_comm (x ⊞ y), cancel]
@[simp] theorem cancel_inside (x y : Word) : x ⊞ (y ⊞ x) = y := by
  rw [add_comm y x, cancel]

/-- Adding the swapped difference replaces the suffix of an alternating sum. -/
theorem replaceSuffix (w a y : Word) :
    (w ⊞ S a) ⊞ S (y ⊞ a) = w ⊞ S y := by
  rw [S_add, add_assoc, cancel_inside]

/-- First ray positive, second negative. Every encounter uses this same rule. -/
def meet (t : State) : State :=
  let ((a,x),(b,y)) := t
  ((y,x ⊞ S (y ⊞ a)), (x,x ⊞ S (y ⊞ b)))

def undo (u : State) : State :=
  let ((c,p),(d,q)) := u
  ((c ⊞ S (d ⊞ p),d), (c ⊞ S (d ⊞ q),c))

@[simp] theorem undo_meet (t : State) : undo (meet t) = t := by
  rcases t with ⟨⟨a,x⟩,⟨b,y⟩⟩
  change ((y ⊞ S (x ⊞ (x ⊞ S (y ⊞ a))),x),
          (y ⊞ S (x ⊞ (x ⊞ S (y ⊞ b))),y)) = _
  rw [cancel, cancel, S_twice, S_twice, cancel, cancel]

@[simp] theorem meet_undo (u : State) : meet (undo u) = u := by
  rcases u with ⟨⟨a,x⟩,⟨b,y⟩⟩
  change ((a,b ⊞ S (a ⊞ (a ⊞ S (b ⊞ x)))),
          (b,b ⊞ S (a ⊞ (a ⊞ S (b ⊞ y))))) = _
  rw [cancel, cancel, S_twice, S_twice, cancel, cancel]

def plusKey (r : Ray) : Word := r.2 ⊞ S r.1
def minusKey (r : Ray) : Word := r.2 ⊞ r.1

theorem plus_preserved (t : State) :
    plusKey (meet t).1 = plusKey t.1 := by
  rcases t with ⟨⟨a,x⟩,⟨b,y⟩⟩
  change x ⊞ S (y ⊞ a) ⊞ S y = x ⊞ S a
  rw [S_add, add_assoc, cancel_right]

theorem minus_swapped (t : State) :
    minusKey (meet t).2 = S (minusKey t.2) := by
  rcases t with ⟨⟨a,x⟩,⟨b,y⟩⟩
  exact cancel_right x (S (y ⊞ b))

theorem equal_second (t : State) (h : t.1.1 = t.2.1) :
    (meet t).1.2 = (meet t).2.2 := by
  rcases t with ⟨⟨a,x⟩,⟨b,y⟩⟩
  change a = b at h
  subst b
  rfl

/-- Alternating XOR of n successive words starting at origin i, unswapped first. -/
def alt (W : Nat → Word) (i : Nat) : Nat → Word
  | 0 => zero
  | n+1 => W i ⊞ S (alt W (i+1) n)

/-- An arbitrary first layer. The second parameter is the number
of strictly interior origins, increasing by one on either ray. -/
def propagate (B : Nat → State) (i : Nat) : Nat → State
  | 0 => B i
  | n+1 => ((meet (propagate B i n)).1, (meet (propagate B (i+1) n)).2)

/-- Copies arrive crossed after one intermediate visit on each ray.
This structural identity uses no equality assumption. -/
theorem crossed (B : Nat → State) (i n : Nat) :
    (propagate B i (n+2)).1.1 = (meet (propagate B (i+1) n)).2.2 ∧
    (propagate B i (n+2)).2.1 = (meet (propagate B (i+1) n)).1.2 :=
  ⟨rfl,rfl⟩

def defect (t : State) : Word := t.1.1 ⊞ t.2.1

/-- An incoming disagreement travels along the diagonal of returns.
Agreement is maintained. No discrepancy is corrected by this rule. -/
theorem defect_travels (B : Nat → State) (i n : Nat) :
    defect (propagate B i (n+2)) = S (defect (propagate B (i+1) n)) := by
  let t := propagate B (i+1) n
  let a := t.1.1
  let b := t.2.1
  let x := t.1.2
  let y := t.2.2
  change (x ⊞ S (y ⊞ b)) ⊞ (x ⊞ S (y ⊞ a)) = S (a ⊞ b)
  rw [← add_assoc, cancel_right, ← S_add, ← add_assoc, cancel_right, add_comm]

/-- Boundary specialized to one private two-bit word shared by the two
rays from each origin. The first word starts at the common zero. -/
def incoming (W : Nat → Word) (i n : Nat) : State :=
  propagate (fun j => ((zero, W j), (zero, W (j+1)))) i n

theorem incoming_succ (W : Nat → Word) (i n : Nat) :
    incoming W i (n+1) =
    ((meet (incoming W i n)).1, (meet (incoming W (i+1) n)).2) := rfl

/-- Closed form for the entire incoming state at (i,i+n+1). -/
def form (W : Nat → Word) (i n : Nat) : State :=
  let k := alt W (i+1) n
  ((k,alt W i (n+1)), (k,alt W (i+1) (n+1)))

theorem form_meet (W : Nat → Word) (i n : Nat) :
    meet (form W i n) =
      ((alt W (i+1) (n+1),alt W i (n+2)),
       (alt W i (n+1),alt W i (n+2))) := by
  let y := alt W (i+1) (n+1)
  let x := alt W i (n+1)
  let a := alt W (i+1) n
  change ((y,(W i ⊞ S a) ⊞ S (y ⊞ a)), (x,(W i ⊞ S a) ⊞ S (y ⊞ a))) =
    ((y, W i ⊞ S y), (x, W i ⊞ S y))
  rw [replaceSuffix]

theorem stream (W : Nat → Word) (i n : Nat) :
    incoming W i n = form W i n := by
  induction n generalizing i with
  | zero =>
    change ((zero,W i),(zero,W (i+1))) =
      ((zero,W i ⊞ zero),(zero,W (i+1) ⊞ zero))
    rw [add_zero, add_zero]
  | succ n ih =>
    rw [incoming_succ, ih i, ih (i+1), form_meet, form_meet]
    rfl

theorem outgoing (W : Nat → Word) (i n : Nat) :
    meet (incoming W i n) =
      ((alt W (i+1) (n+1),alt W i (n+2)),
       (alt W i (n+1),alt W i (n+2))) := by
  rw [stream, form_meet]

/-- Both first words agree at every visit. -/
theorem agreement (W : Nat → Word) (i n : Nat) :
    (incoming W i n).1.1 = (incoming W i n).2.1 := by
  rw [stream]
  rfl

/-- A visit (i+1,j) writes K twice. After one intervening crossing on
each ray, (i,j+1) receives these copies as its two first words. -/
theorem read_again (W : Nat → Word) (i n : Nat) :
    let issued := meet (incoming W (i+1) n)
    let back := incoming W i (n+2)
    issued.1.2 = back.1.1 ∧ issued.2.2 = back.2.1 ∧
    back.1.1 = back.2.1 ∧ back.1.1 = alt W (i+1) (n+2) := by
  dsimp only
  rw [outgoing, stream W i (n+2)]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-! A separate counting ingredient for a closed return, independent of
the two-ray dynamics. The state set can be arbitrary. The same injective
operation is used at each step. -/
section Return
variable {α : Type} (T : α → α) (G : α → Prop)

def run : Nat → α → α
  | 0, x => x
  | n+1, x => T (run n x)

def stays (x : α) (n : Nat) : Prop :=
  ∀ k : Nat, 0 < k → k ≤ n → G (run T k x)

variable (inj : ∀ u v, T u = T v → u = v)
include inj

theorem age_unequal (x y : α) (i j : Nat) (h : i < j)
    (outside : ¬ G x) (inside : stays T G y j) :
    run T i x ≠ run T j y := by
  induction i generalizing j with
  | zero =>
    intro e
    change x = run T j y at e
    exact outside (e.symm ▸ inside j h (Nat.le_refl j))
  | succ i ih =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ j =>
      intro e
      have prev : stays T G y j :=
        fun k hk hkj => inside k hk (Nat.le_trans hkj (Nat.le_succ j))
      exact ih j (Nat.lt_of_succ_lt_succ h) prev (inj _ _ e)

theorem age_distinguishes (x y : α) (i j : Nat)
    (ox : ¬ G x) (oy : ¬ G y) (ix : stays T G x i) (iy : stays T G y j)
    (e : run T i x = run T j y) : i = j ∧ x = y := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (age_unequal T G inj x y i j h ox iy e)
  · subst j
    refine ⟨rfl, ?_⟩
    clear ix iy
    induction i with
    | zero => exact e
    | succ i ih => exact ih (inj _ _ e)
  · exact False.elim (age_unequal T G inj y x j i h oy ix e.symm)

end Return
end Distinctions.Observer.ReturnHome
