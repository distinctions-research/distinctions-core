module

public import Std

@[expose] public section

/-!
Three colors, relative parity with an arbitrary fixed slot matching, and the
obstruction to choosing compatible local cyclic orders on a connected graph.
-/
namespace ReturnHome.Relative

set_option maxHeartbeats 3000000
abbrev D := Fin 3
abbrev Frame := D × Bool

def act (f : Frame) (x : D) := if f.2 then f.1-x else f.1+x
def compose (f g : Frame) : Frame := (act f g.1, f.2 ^^ g.2)

theorem faithfully : ∀ f g : Frame, (∀ i : D, act f i = act g i) → f = g := by
  simp only [Prod.forall]
  decide

theorem compose_act : ∀ (f g : Frame) (i : D),
    act (compose f g) i = act f (act g i) := by
  simp only [Prod.forall]
  decide

theorem frame_permutation : ∀ f : Frame, (∀ i j : D, act f i = act f j → i=j) ∧
    (∀ j : D, ∃ i : D, act f i = j) := by
  simp only [Prod.forall]
  decide

/-- No other frame type is silently excluded. -/
theorem exhaust (f : D → D) (h : Function.Injective f) : ∃ a : Frame, f = act a := by
  have enum : ∀ x y z : D, x ≠ y → x ≠ z → y ≠ z →
      ∃ (i : D) (o : Bool), act (i,o) 0 = x ∧ act (i,o) 1 = y ∧ act (i,o) 2 = z := by
    decide
  obtain ⟨i,o,h0,h1,h2⟩ := enum (f 0) (f 1) (f 2)
    (fun e => (by decide : (0:D) ≠ 1) (h e))
    (fun e => (by decide : (0:D) ≠ 2) (h e))
    (fun e => (by decide : (1:D) ≠ 2) (h e))
  refine ⟨(i,o), ?_⟩
  funext x
  have hx := (show ∀ y : D, y=0 ∨ y=1 ∨ y=2 by decide) x
  rcases hx with rfl|rfl|rfl
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm

/-- The matching is from left physical slots to right physical slots.
Each side maps physical slots to a common set of color labels. -/
def test (left right matching : Frame) (i : D) : Nat :=
  if act left i = act right (act matching i) then 1 else 0

def count (left right matching : Frame) : Nat :=
  test left right matching 0 + test left right matching 1 + test left right matching 2

def odd (left right matching : Frame) := left.2 ^^ right.2 ^^ matching.2

theorem complete_counts : ∀ f g m : Frame,
    if odd f g m then count f g m = 1 else count f g m = 0 ∨ count f g m = 3 := by
  simp only [Prod.forall]
  decide

theorem residue (f g m : Frame) :
    count f g m % 3 = if odd f g m then 1 else 0 := by
  have h := complete_counts f g m
  split at h
  · rename_i h1
    rw [h, ite_eq_left h1]
  · rename_i h0
    rw [ite_eq_right h0]
    rcases h with hx|hx <;> rw [hx] <;> decide

/-! Undirected matching graph, possibly with parallel edges. The
orientation discrepancy on an edge is the edge's Boolean label. -/
variable {A : Type}
abbrev Graph (A : Type) := A → A → Bool → Prop

inductive Path (E : Graph A) : A → A → Bool → Prop where
  | nil (x) : Path E x x false
  | step {x y z a b} : Path E x y a → E y z b → Path E x z (a ^^ b)

def Symmetric (E : Graph A) := ∀ {x y b}, E x y b → E y x b
def Compatible (E : Graph A) (f : A → Bool) := ∀ {x y b}, E x y b → f y = (f x ^^ b)

theorem path_join {E : Graph A} {x y z : A} {a b : Bool}
    (h : Path E x y a) (k : Path E y z b) : Path E x z (a ^^ b) := by
  induction k with
  | nil => simpa using h
  | step _ e ih =>
    rw [← Bool.xor_assoc]
    exact .step ih e

theorem path_back {E : Graph A} (sym : Symmetric E) {x y : A} {a : Bool}
    (h : Path E x y a) : Path E y x a := by
  induction h with
  | nil => exact .nil _
  | @step y z a b _ e ih =>
    have hb : Path E z y b := by simpa using Path.step (.nil z) (sym e)
    rw [Bool.xor_comm]
    exact path_join hb ih

theorem path_predict {E : Graph A} {x y : A} {a : Bool} {f : A → Bool}
    (ok : Compatible E f) (h : Path E x y a) : f y = (f x ^^ a) := by
  induction h with
  | nil => simp
  | step _ e ih => rw [ok e, ih, Bool.xor_assoc]

/-- A rooted connected matching graph admits a compatible labeling exactly
when every closed walk has even matching parity. -/
theorem holonomy (E : Graph A) (root : A) (sym : Symmetric E)
    (connected : ∀ x, ∃ b, Path E root x b) :
    (∃ f, Compatible E f) ↔ (∀ x b, Path E x x b → b = false) := by
  constructor
  · rintro ⟨f,ok⟩ x b h
    have h1 := path_predict (E := E) (f := f) ok h
    exact (show ∀ a b : Bool, a = (a ^^ b) → b=false by decide) _ _ h1
  · intro loops
    let f : A → Bool := fun x => Classical.choose (connected x)
    have hf (x : A) : Path E root x (f x) := Classical.choose_spec (connected x)
    refine ⟨f, ?_⟩
    intro x y b e
    have back := path_back (E := E) sym (hf y)
    have h := loops root _ (path_join (.step (hf x) e) back)
    exact (show ∀ a b : Bool, (a ^^ b) = false → b = a by decide) _ _ h

theorem up_to_flip (E : Graph A) (root : A) (connected : ∀ x, ∃ b, Path E root x b)
    {f g : A → Bool} (ok : Compatible E f) (ok' : Compatible E g) :
    ∀ x, (f x ^^ g x) = (f root ^^ g root) := by
  intro x
  obtain ⟨b,h⟩ := connected x
  rw [path_predict (E := E) (f := f) ok h, path_predict (E := E) (f := g) ok' h]
  exact (show ∀ i j k : Bool, ((i ^^ k) ^^ (j ^^ k)) = (i ^^ j) by decide) _ _ _

#print axioms faithfully
#print axioms compose_act
#print axioms frame_permutation
#print axioms exhaust
#print axioms complete_counts
#print axioms residue
#print axioms path_join
#print axioms path_back
#print axioms path_predict
#print axioms holonomy
#print axioms up_to_flip

end ReturnHome.Relative
