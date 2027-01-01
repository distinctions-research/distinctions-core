module

public import Std

@[expose] public section

/-!
# Which walls can confine a moving error?

An inverse that preserves a quiet neighborhood forces a nonquiet
successor somewhere in range. This part assumes the inverse condition
and uses signed positions on a line.
-/
namespace Distinctions.Observer.WitnessMerge.Barrier

abbrev Field := Nat → Int → Prop

def Near (r x y : Int) : Prop := x-r ≤ y ∧ y ≤ x+r

def InverseQuiet (D : Field) (r : Int) : Prop :=
  ∀ (t : Nat) (x : Int), (∀ y, Near r x y → ¬ D (t+1) y) → ¬ D t x

theorem successor {D : Field} {r x : Int} {t : Nat}
    (law : InverseQuiet D r) (h : D t x) :
    ∃ y, Near r x y ∧ D (t+1) y := by
  apply Classical.byContradiction
  intro e
  exact law t x (fun y n d => e ⟨y,n,d⟩) h

def Fenced (D : Field) (r a b : Int) (T : Nat) : Prop :=
  ∀ (t : Nat), T ≤ t → ∀ (x : Int), a-r ≤ x → x ≤ b+r →
    (x < a ∨ b < x) → ¬ D t x

theorem stays {D : Field} {r a b x : Int} {T : Nat}
    (law : InverseQuiet D r) (wall : Fenced D r a b T)
    (left : a ≤ x) (right : x ≤ b) (hx : D T x) (k : Nat) :
    ∃ y, a ≤ y ∧ y ≤ b ∧ D (T+k) y := by
  induction k with
  | zero => exact ⟨x,left,right,hx⟩
  | succ k ih =>
    obtain ⟨u,au,ub,du⟩ := ih
    obtain ⟨y,⟨lo,hi⟩,dy⟩ := successor law du
    have inside : ¬ (y < a ∨ b < y) := by
      intro out
      exact wall (T+k+1) (by omega) y (by omega) (by omega) out dy
    exact ⟨y,by omega,by omega,dy⟩

def Charge (D P : Field) : Prop :=
  ∀ (t : Nat) (x : Int), D (t+1) x → P t x ∨ P (t+1) x

theorem publicWitness {D P : Field} {r a b x : Int} {T : Nat}
    (law : InverseQuiet D r) (wall : Fenced D r a b T)
    (left : a ≤ x) (right : x ≤ b) (hx : D T x)
    (fee : Charge D P) (k : Nat) :
    ∃ y, a ≤ y ∧ y ≤ b ∧ (P (T+k) y ∨ P (T+k+1) y) := by
  obtain ⟨y,ay,yb,dy⟩ := stays law wall left right hx (k+1)
  exact ⟨y,ay,yb,fee (T+k) y dy⟩

theorem wallsOfAlignment {D P : Field} {r a b : Int} {T : Nat}
    (fee : Charge D P)
    (wall : ∀ (t : Nat), T ≤ t → ∀ (x : Int), a-r ≤ x → x ≤ b+r →
      (x < a ∨ b < x) → ¬ P t x) :
    Fenced D r a b (T+1) := by
  intro t ht x lo hi o h
  cases t with
  | zero => omega
  | succ t =>
    cases fee t x h with
    | inl h' => exact wall t (by omega) x lo hi o h'
    | inr h' => exact wall (t+1) (by omega) x lo hi o h'

theorem cone {D : Field} {r x : Int} {T : Nat}
    (law : InverseQuiet D r) (hx : D T x) (k : Nat) :
    ∃ y, Near ((k : Int)*r) x y ∧ D (T+k) y := by
  induction k with
  | zero => exact ⟨x,by simp [Near],hx⟩
  | succ k ih =>
    obtain ⟨u,⟨lo,hi⟩,du⟩ := ih
    obtain ⟨y,⟨lo',hi'⟩,dy⟩ := successor law du
    refine ⟨y,?_,dy⟩
    simp only [Near,Int.natCast_succ,Int.add_mul,Int.one_mul]
    constructor <;> omega

end Distinctions.Observer.WitnessMerge.Barrier
