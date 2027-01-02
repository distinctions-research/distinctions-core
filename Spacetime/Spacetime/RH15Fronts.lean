module

public import Std

@[expose] public section

/-! True projects to the A family, false to the B family. Canonical
labels are a proof device. The live rule reads two adjacent glyphs only. -/
namespace ReturnHome.Fronts
inductive Glyph where
  | A | a | C | B | b | D
  deriving DecidableEq
open Glyph
abbrev Word := List Bool
abbrev Strip := List Glyph

def species : Glyph → Bool
  | A | a | C => true
  | B | b | D => false

def hop : Glyph → Glyph → Option (Glyph × Glyph)
  | A,B => some (b,a) | b,a => some (A,B)
  | B,A => some (a,b) | a,b => some (B,A)
  | a,B => some (D,a) | D,a => some (a,B)
  | B,a => some (a,D) | a,D => some (B,a)
  | A,b => some (b,C) | b,C => some (A,b)
  | b,A => some (C,b) | C,b => some (b,A)
  | C,D => some (D,C) | D,C => some (C,D)
  | _,_ => none

theorem unordered (x y : Glyph) : hop y x = (hop x y).map Prod.swap := by
  cases x <;> cases y <;> rfl

theorem involution (x y u v : Glyph) (h : hop x y = some (u,v)) :
    hop u v = some (x,y) ∧ species u = species y ∧ species v = species x ∧
    species x ≠ species y := by
  cases x <;> cases y <;> simp only [hop,Option.some.injEq,Prod.mk.injEq,
    reduceCtorEq] at h <;> first | contradiction | (obtain ⟨rfl,rfl⟩ := h; decide)

def seen : Word → Bool
  | [] => false
  | x::w => (!x) || seen w

def later : Word → Bool
  | [] => false
  | x::w => x || later w

/-- s means some B to the left. t means some A to the right. -/
def label (s t x : Bool) : Glyph :=
  if x then (if s then (if t then C else a) else A)
  else (if t then (if s then D else b) else B)

theorem forget_label : ∀ s t x, species (label s t x) = x := by decide

def lift (s t : Bool) : Word → Strip
  | [] => []
  | x::w => label s (later w || t) x :: lift (s || !x) t w

def code := lift false false

theorem projection (s t : Bool) (w : Word) : (lift s t w).map species = w := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih => simp [lift,forget_label,ih]

theorem unique (v w : Word) (h : code v = code w) : v = w := by
  have p := congrArg (List.map species) h
  simpa only [code,projection] using p

theorem later_add (u v : Word) : later (u++v) = (later u || later v) := by
  induction u with
  | nil => simp [later]
  | cons x u ih => simp [later,ih,Bool.or_assoc]

theorem lift_add (s t : Bool) (u v : Word) :
    lift s t (u++v) = lift s (later v || t) u ++ lift (s || seen u) t v := by
  induction u generalizing s with
  | nil => simp [lift,seen]
  | cons x u ih => simp [lift,seen,later_add,ih,Bool.or_assoc]

def first (s t x y : Bool) := label s (y || t) x
def second (s t x y : Bool) := label (s || !x) t y

theorem local_table : ∀ s t x y,
    hop (first s t x y) (second s t x y) =
      if x = y then none else some (first s t y x,second s t y x) := by decide

theorem pair (u v : Word) (x y : Bool) :
    code (u++x::y::v) =
      lift false (x || y || later v) u ++
        first (seen u) (later v) x y :: second (seen u) (later v) x y ::
        lift (seen u || !x || !y) false v := by
  simp [code,lift_add,lift,first,second,later,Bool.or_assoc]

theorem legal (u v : Word) (x y : Bool) :
    ∃ (l r : Strip) (i j k m : Glyph),
    l.length = u.length ∧
    code (u++x::y::v) = l++i::j::r ∧
    code (u++y::x::v) = l++k::m::r ∧
    hop i j = (if x = y then none else some (k,m)) := by
  refine ⟨lift false (x || y || later v) u, lift (seen u || !x || !y) false v,
    first (seen u) (later v) x y, second (seen u) (later v) x y,
    first (seen u) (later v) y x, second (seen u) (later v) y x,?_,
    pair u v x y,?_,local_table _ _ _ _⟩
  · have h := congrArg List.length (projection false (x || y || later v) u)
    simpa only [List.length_map] using h
  · rw [pair, Bool.or_comm y x, Bool.or_assoc (seen u) (!y) (!x),
      Bool.or_comm (!y) (!x), ← Bool.or_assoc]

theorem monotone_A (n : Nat) (t : Bool) :
    lift false t (List.replicate n true) = List.replicate n A ∧
      seen (List.replicate n true) = false := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [List.replicate_succ,lift,seen,label,ih]

theorem monotone_B (n : Nat) (s : Bool) :
    lift s false (List.replicate n false) = List.replicate n B ∧
      later (List.replicate n false) = false := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [List.replicate_succ,lift,later,label,(ih s).2,(ih true).1]

theorem source (n m : Nat) :
    code (List.replicate n true ++ List.replicate m false) =
      List.replicate n A ++ List.replicate m B := by
  rw [code,lift_add,(monotone_A _ _).1,(monotone_B _ _).1]

def spent (x : Bool) := if x then C else D

theorem middle (v : Word) : lift true true v = v.map spent := by
  induction v with
  | nil => rfl
  | cons x w ih => cases x <;> simp [lift,label,spent,ih]

theorem two_tips (n m : Nat) (v : Word) :
    code (List.replicate n true ++ false::(v ++ true::List.replicate m false)) =
    List.replicate n A ++ b::(v.map spent ++ a::List.replicate m B) := by
  rw [code,lift_add,(monotone_A _ _).1,(monotone_A _ false).2]
  simp only [lift,later_add,later,Bool.or_true,Bool.true_or,
    Bool.or_false,Bool.not_false,label,lift_add,middle,(monotone_B _ false).2,
    (monotone_B _ _).1]
  rfl
#print axioms unordered
#print axioms involution
#print axioms forget_label
#print axioms projection
#print axioms unique
#print axioms later_add
#print axioms lift_add
#print axioms local_table
#print axioms pair
#print axioms legal
#print axioms monotone_A
#print axioms monotone_B
#print axioms source
#print axioms middle
#print axioms two_tips
end ReturnHome.Fronts
