module

public import Distinctions.Observer.RallyLostGas
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Full returns at every positive length

The central encounter and each fixed pair of successful flanks are
involutions. Reversing an entire history exchanges low and high initial
marks after a shift of the two frame origins. A separate symmetry flips
the low bits. Both maps preserve the absence of earlier full returns.
-/

namespace Distinctions.Observer.Lost.Gas

local infixl:65 " ⊞ " => add

def frame (g : Mark) (x : State) : State := ⟨x.a,x.b,x.p ⊞ g,x.q ⊞ g⟩

theorem center_frame (g : Mark) (x : State) : center (frame g x) = frame g (center x) := by
  simp only [center,frame,gap,commute x.p g,commute x.q g]

theorem side_frame (g : Mark) (x : State) (f : Flanks) :
    side (frame g x) f = frame g (side x f) := by
  simp only [side,frame,commute x.p g,commute x.q g]

def mirror (g : Mark) (x : State) : State := frame g (center x)

theorem mirror_twice (g : Mark) : Function.Involutive (mirror g) := by
  intro x
  unfold mirror
  rw [center_frame,center_twice]
  simp only [frame,cancel]

theorem mirror_step (g : Mark) (x : State) (f : Flanks) :
    step (mirror g (step x f)) f = mirror g x := by
  unfold step mirror
  rw [center_frame,center_twice,side_frame,side_twice]

theorem mirror_meet (g : Mark) (x : State) (f : Flanks) :
    meet (mirror g (step x f)) f = meet x f := by
  unfold meet mirror
  rw [center_frame,center_twice]
  exact side_allowed _ _

theorem mirror_start : ∀ g a : Mark, g = 1 ∨ g = 2 →
    mirror g (start g a) = start g (a ⊞ alpha g) := by decide

def rename (x : State) : State := ⟨x.a ⊞ 1,x.b ⊞ 1,x.p,x.q⟩

theorem rename_twice : Function.Involutive rename := by
  intro x
  simp only [rename,cancel]

theorem rename_center (x : State) : center (rename x) = rename (center x) := by
  simp only [center,rename,gap,diff]
  simp only [commute x.a 1,commute x.b 1]

theorem rename_step (x : State) (f : Flanks) : step (rename x) f = rename (step x f) := by
  rw [step,rename_center,step]
  simp only [side,rename,commute (center x).a 1,commute (center x).b 1]

theorem rename_meet (x : State) (f : Flanks) : meet (rename x) f = meet x f := by
  have stable : ∀ a d : Mark, turn (a ⊞ 1) d = turn a d := by decide
  rw [meet,rename_center,meet]
  simp only [allowed,rename,stable]

theorem rename_start (g a : Mark) : rename (start g a) = start g (a ⊞ 1) := by
  simp only [rename,start,commute a g 1]

/-- A path of positive length. The predicate applies at every internal
junction, leaving the endpoints unrestricted. -/
inductive Walk (P : State → Prop) : State → List Flanks → State → Prop
  | one {x f} : meet x f = true → Walk P x [f] (step x f)
  | join {x y z u v} : Walk P x u y → P y → Walk P y v z → Walk P x (u++v) z

variable {P : State → Prop} {x y : State} {l : List Flanks}

theorem run_append (x : State) (u v : List Flanks) :
    run x (u++v) = run (run x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons f fs ih => exact ih (step x f)

theorem Walk.arrive (h : Walk P x l y) : run x l = y := by
  induction h with
  | one => rfl
  | join _ _ _ l r => rw [run_append,l,r]

theorem Walk.nonempty (h : Walk P x l y) : l ≠ [] := by
  induction h with
  | one => simp
  | join _ _ _ p _ => simp [p]

/-- The path predicate really tests every proper nonempty prefix. -/
theorem Walk.inside (h : Walk P x l y) (u v : List Flanks)
    (cut : l = u++v) (a : u ≠ []) (b : v ≠ []) : P (run x u) := by
  induction h generalizing u v with
  | one =>
    have len := congrArg List.length cut
    simp only [List.length_cons,List.length_nil,List.length_append] at len
    have aa := List.length_pos_of_ne_nil a
    have bb := List.length_pos_of_ne_nil b
    omega
  | join left ok right ih jh =>
    rcases List.append_eq_append_iff.mp cut with ⟨w,rfl,rfl⟩|⟨w,rfl,rfl⟩
    · rw [run_append,left.arrive]
      by_cases h : w = []
      · subst w; exact ok
      exact jh _ _ rfl h b
    · by_cases h : w = []
      · subst w
        rw [List.append_nil] at left
        rw [left.arrive]
        exact ok
      exact ih _ _ rfl a h

def guard (first : Bool) (fromState y : State) := first = true → y ≠ fromState

theorem Walk.reflect (g : Mark) {first : Bool} {a : State} (h : Walk (guard first a) x l y) :
    Walk (guard first (mirror g a)) (mirror g y) l.reverse (mirror g x) := by
  induction h with
  | one meet =>
    have one := Walk.one (P := guard first (mirror g a)) ((mirror_meet g _ _).trans meet)
    rw [mirror_step] at one
    exact one
  | join _ ok _ ih jh =>
    rw [List.reverse_append]
    exact jh.join (fun cond eq => ok cond ((mirror_twice g).injective eq)) ih

theorem Walk.relabel {first : Bool} {a : State} (h : Walk (guard first a) x l y) :
    Walk (guard first (rename a)) (rename x) l (rename y) := by
  induction h with
  | one meet =>
    rw [← rename_step]
    exact Walk.one ((rename_meet _ _).trans meet)
  | join _ ok _ ih jh =>
    exact ih.join (fun cond eq => ok cond (rename_twice.injective eq)) jh

/-- Histories are lists of actual flank choices. Multiple proofs of
survival do not change the count. -/
def Loops (x : State) (first : Bool) (n : ℕ) :=
  {l : List.Vector Flanks n // Walk (guard first x) x l.val x}

noncomputable instance (x : State) (first : Bool) (n : ℕ) : Fintype (Loops x first n) := by
  classical
  unfold Loops
  exact Fintype.ofFinite _

def reverse (g : Mark) (x : State) (first : Bool) (n : ℕ) :
    Loops x first n ≃ Loops (mirror g x) first n where
  toFun l := ⟨⟨l.val.val.reverse,(List.length_reverse).trans l.val.property⟩,l.property.reflect g⟩
  invFun l := ⟨⟨l.val.val.reverse,(List.length_reverse).trans l.val.property⟩,by
    have h := l.property.reflect g
    rw [mirror_twice g x] at h
    exact h⟩
  left_inv l := Subtype.ext (Subtype.ext (List.reverse_reverse _))
  right_inv l := Subtype.ext (Subtype.ext (List.reverse_reverse _))

def reindex (x : State) (first : Bool) (n : ℕ) :
    Loops x first n ≃ Loops (rename x) first n where
  toFun l := ⟨l.val,l.property.relabel⟩
  invFun l := ⟨l.val,by
    have h := l.property.relabel
    rw [rename_twice x] at h
    exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def fullCount (g a : Mark) (first : Bool) (n : ℕ) :=
  Fintype.card (Loops (start g a) first n)

/-- Conditional on a full return there is no bias in either absolute
mark, including when earlier full returns are excluded. -/
theorem regeneration (g : Mark) (active : g = 1 ∨ g = 2) (a b : Mark)
    (first : Bool) (n : ℕ) : fullCount g a first n = fullCount g b first n := by
  have shift (i : Mark) : fullCount g i first n = fullCount g (i ⊞ 1) first n := by
    have h := Fintype.card_congr (reindex (start g i) first n)
    rw [rename_start] at h
    exact h
  have other (i : Mark) : fullCount g i first n = fullCount g (i ⊞ alpha g) first n := by
    have h := Fintype.card_congr (reverse g (start g i) first n)
    rw [mirror_start g i active] at h
    exact h
  have connected : ∀ g a b : Mark, g = 1 ∨ g = 2 →
      b = a ∨ b = a ⊞ 1 ∨ b = a ⊞ alpha g ∨ b = a ⊞ alpha g ⊞ 1 := by decide
  rcases connected g a b active with rfl|rfl|rfl|rfl
  · rfl
  · exact shift _
  · exact other _
  · exact (other _).trans (shift _)

end Distinctions.Observer.Lost.Gas
