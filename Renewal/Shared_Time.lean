module

public import Std

@[expose] public section

/-!
# Reciprocal handoff

Finite, deterministic core of Alignment.md. Each port carries one
alphabet symbol. The proof uses no distribution on signs or tags.
Probabilistic, quantum and asymptotic claims remain written arguments.
-/
namespace SharedTime
variable {A V : Type}

def exchange (m : A × A) := (m.2,m.1)
def first (x y : A) (s : Bool) := if s then x else y
def last (x y : A) (s : Bool) := if s then y else x
def before (x y : A) (s t : Bool) := (first x y s,first y x t)
def after (x y : A) (s t : Bool) := (last x y s,last y x t)
def pass (x y : A) (s t : Bool) :=
  exchange (before x y s t) = after x y s t

theorem involution (m : A × A) : exchange (exchange m) = m := rfl

theorem reverse (x y : A) (s t : Bool) :
    before x y (!s) (!t) = after x y s t := by
  cases s <;> cases t <;> rfl

theorem exact_edge (x y : A) (s t : Bool) :
    pass x y s t ↔ s = t ∨ x = y := by
  cases s <;> cases t <;>
    simp [pass,exchange,before,after,first,last,eq_comm]

theorem time_neutral (x y : A) (s t : Bool) :
    pass x y (!s) (!t) ↔ pass x y s t := by
  simp [exact_edge]

theorem local_unique (x y : A) (h : x ≠ y) (s t : Bool)
    (g : first x y s = first x y t) : s = t := by
  cases s <;> cases t <;> simp_all [first,Ne.symm h]

-- At an opposite edge, fixing the visible initial tag permits at most
-- one choice of the missing one for ANY deterministic evolution.
theorem missing_unique (f : A × A → A × A) (x y z : A)
    (h : f (before x y true false) = after x y true false)
    (g : f (before x z true false) = after x z true false) : y = z := by
  change f (x,x) = (y,y) at h
  change f (x,x) = (z,z) at g
  exact congrArg Prod.fst (h.symm.trans g)

-- Exact number of opposite choices over finite alphabets represented
-- by a list without repeats.
theorem one_match [DecidableEq A] (L : List A) (x : A)
    (u : L.Nodup) (h : x ∈ L) :
    (L.filter (fun y => decide (x = y))).length = 1 := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    have t := List.nodup_cons.mp u
    by_cases z : x = a
    · subst a
      have no : L.filter (fun y => decide (x = y)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        intro e
        rw [←e] at hy
        exact t.1 hy
      simp [no]
    · have hz : x ∈ L := by simpa [z] using h
      simp [z,ih t.2 hz]

-- Every differing edge transmits agreement. No choice of path
-- or spanning tree is required.
inductive Connected (E : V → V → Prop) : V → V → Prop where
  | refl (v : V) : Connected E v v
  | step {a b c : V} : Connected E a b → E b c → Connected E a c

theorem path_agreement (E : V → V → Prop) (x y : V → V → A) (s : V → Bool)
    (service : ∀ a b, E a b → pass (x a b) (y a b) (s a) (s b))
    (diff : ∀ a b, E a b → x a b ≠ y a b)
    {a b : V} (h : Connected E a b) : s a = s b := by
  induction h with
  | refl => rfl
  | @step u v _ e ih =>
    exact ih.trans (((exact_edge _ _ _ _).mp (service u v e)).resolve_right (diff u v e))

-- Local port conventions may differ. Their XORs along a path
-- determine the required endpoint relation.
inductive Signed (E : V → V → Prop) (w : V → V → Bool) : V → V → Bool → Prop where
  | refl (v : V) : Signed E w v v false
  | step {a b c : V} {p : Bool} : Signed E w a b p → E b c →
      Signed E w a c (p ^^ w b c)

theorem path_parity (E : V → V → Prop) (w : V → V → Bool) (s : V → Bool)
    (ok : ∀ a b, E a b → s b = (s a ^^ w a b))
    {a b : V} {p : Bool} (h : Signed E w a b p) : s b = (s a ^^ p) := by
  induction h with
  | refl => simp
  | @step u v q _ e ih =>
    rw [ok u v e,ih]
    cases s a <;> cases q <;> cases w u v <;> rfl

theorem odd_loop (E : V → V → Prop) (w : V → V → Bool) (s : V → Bool)
    {a : V} (h : Signed E w a a true) :
    ¬ (∀ u v, E u v → s v = (s u ^^ w u v)) := by
  intro ok
  have z := path_parity E w s ok h
  cases e : s a <;> simp [e] at z

end SharedTime
