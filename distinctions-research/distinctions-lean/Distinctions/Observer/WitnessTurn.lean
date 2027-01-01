module

public import Std

@[expose] public section

/-!
The local four-letter and six-letter encounters. Lean 4.19.0, Std only.

The incoming control is an argument, held fixed in the local inverse.
All finite tables, including off-trajectory cases, are checked by kernel
reduction. The three-encounter conclusions allow independent arbitrary
controls at the three visits. There is no assumption on a distribution
or on the global wiring of controls.
-/

namespace Distinctions.Observer.WitnessTurn

abbrev Color := Fin 4
abbrev Letter := Fin 6

def S (x : Color) : Color := if x = 1 then 2 else if x = 2 then 1 else x
def add (x y : Color) : Color := Fin.ofNat' 4 (Nat.xor x.val y.val)
local infixl:65 " ⊞ " => add

theorem swap_twice : ∀ x : Color, S (S x) = x := by decide

theorem swap_add : ∀ x y : Color, S (x ⊞ y) = S x ⊞ S y := by decide

/-! Four letters. Both the private register and the control are colors. -/
namespace Four

abbrev State := Color × Color

def write (u e h : Color) : Color := e ⊞ h ⊞ u
def step (u : Color) (p : State) : State :=
  let z := write u p.1 p.2
  (S p.1 ⊞ S z, z)

def undo (u : Color) (p : State) : State :=
  let e := S (p.1 ⊞ S p.2)
  (e, write u e p.2)

theorem label_involution :
    ∀ u e h : Color, write u e (write u e h) = h := by decide

theorem inverse_table :
    ∀ u e h : Color,
    undo u (step u (e,h)) = (e,h) ∧ step u (undo u (e,h)) = (e,h) := by decide

theorem inverse (u : Color) (p : State) :
    undo u (step u p) = p ∧ step u (undo u p) = p :=
  inverse_table u p.1 p.2

/-- The control labels the transition *into* the observed state. -/
theorem visit :
    ∀ u e h : Color, (step u (e,h)).2 = S (step u (e,h)).1 ⊞ e ∧
      u = S (step u (e,h)).1 ⊞ h := by decide

/-- At the second visit one can replace the prior private label
    by the two preceding public colors. -/
theorem recurrence (p₀ p₁ p₂ : State) (u₁ u₂ : Color)
    (h₁ : step u₁ p₀ = p₁) (h₂ : step u₂ p₁ = p₂) :
    p₂.2 = S p₂.1 ⊞ p₁.1 ∧ u₂ = S p₂.1 ⊞ S p₁.1 ⊞ p₀.1 := by
  have assoc : ∀ x y z : Color, x ⊞ (y ⊞ z) = x ⊞ y ⊞ z := by decide
  subst p₂
  subst p₁
  have a := visit u₁ p₀.1 p₀.2
  have b := visit u₂ (step u₁ p₀).1 (step u₁ p₀).2
  refine ⟨b.1, b.2.trans ?_⟩
  exact (congrArg (add (S (step u₂ (step u₁ p₀)).1)) a.1).trans (assoc _ _ _)

end Four

/-! Six letters. Zero is the star, four and five are the two zero marks. -/
namespace Six

abbrev State := Color × Letter

def active (r : Color) : Letter := Fin.ofNat' 6 r.val
def v (h : Letter) : Color := if h.val < 4 then Fin.ofNat' 4 h.val else 0
def C (r : Color) : Letter := if r = 0 then 4 else active r
def Q (r : Color) : Letter := if r = 0 then 5 else active r
def delta (z : Letter) : Color := S (v z)

/-- Star goes to 4, C(r) goes to Q(r + v(u)), and 5 goes to star. -/
def quiet (u h : Letter) : Letter :=
  if h = 0 then 4 else if h = 5 then 0 else Q (v h ⊞ v u)

def unquiet (u z : Letter) : Letter :=
  if z = 4 then 0 else if z = 0 then 5 else C (v z ⊞ v u)

/-- Cycle star, e, S e, with a transposition if e = S e is nonzero. -/
def loud (e : Color) (h : Letter) : Letter :=
  if h = 0 then active e
  else if h = active (S e) then 0
  else if h = active e then active (S e)
  else h

def unloud (e : Color) (z : Letter) : Letter :=
  if z = 0 then active (S e)
  else if z = active e then 0
  else if z = active (S e) then active e
  else z

def write (u : Letter) (e : Color) (h : Letter) : Letter :=
  if e = 0 then quiet u h else loud e h

def read (u : Letter) (e : Color) (z : Letter) : Letter :=
  if e = 0 then unquiet u z else unloud e z

def step (u : Letter) (p : State) : State :=
  let z := write u p.1 p.2
  (S p.1 ⊞ delta z, z)

def undo (u : Letter) (p : State) : State :=
  let e := S (p.1 ⊞ delta p.2)
  (e, read u e p.2)

theorem mark_laws :
    ∀ (r : Color) (u : Letter),
    v (C r) = r ∧ v (Q r) = r ∧ C r ≠ 0 ∧ Q r ≠ 0 ∧
    write u 0 (C r) = Q (r ⊞ v u) := by decide

theorem label_inverse :
    ∀ (u : Letter) (e : Color) (h : Letter),
    read u e (write u e h) = h ∧ write u e (read u e h) = h := by decide

theorem inverse_table :
    ∀ (u : Letter) (e : Color) (h : Letter),
    undo u (step u (e,h)) = (e,h) ∧ step u (undo u (e,h)) = (e,h) := by decide

theorem inverse (u : Letter) (p : State) :
    undo u (step u p) = p ∧ step u (undo u p) = p :=
  inverse_table u p.1 p.2

theorem first :
    ∀ (r : Color) (u₁ : Letter), step u₁ (r,0) = (0,C r) := by decide

theorem second :
    ∀ (r : Color) (u : Letter),
    step u (0,C r) = (S (r ⊞ v u), Q (r ⊞ v u)) := by decide

theorem third :
    ∀ (s : Color) (u₃ : Letter), step u₃ (S s,Q s) = (s,0) := by decide

/-- No exclusions for zero input, zero middle control or cancellation. -/
theorem three_visits (r : Color) (u₁ u u₃ : Letter) :
    step u₁ (r,0) = (0,C r) ∧
    step u (step u₁ (r,0)) = (S (r ⊞ v u), Q (r ⊞ v u)) ∧
    step u₃ (step u (step u₁ (r,0))) = (r ⊞ v u,0) := by
  rw [first, second, third]
  exact ⟨rfl, rfl, rfl⟩

end Six

end Distinctions.Observer.WitnessTurn
