module

public import Init

@[expose] public section

/-! Reconstruction from signed one-hole relations on a common set of cell labels.
    Paths are read from left to right. No finiteness assumption on cells is needed. -/

namespace Formation
universe u v

structure Link (C : Type u) where
  go : C → C
  back : C → C
  outBack : ∀ x, back (go x) = x
  backOut : ∀ x, go (back x) = x

variable {C : Type u} {E : Type v}

def Link.unit : Link C := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def Link.rev (a : Link C) : Link C := ⟨a.back, a.go, a.backOut, a.outBack⟩

def Link.seq (a b : Link C) : Link C where
  go x := b.go (a.go x)
  back x := a.back (b.back x)
  outBack x := by rw [b.outBack, a.outBack]
  backOut x := by rw [a.backOut, b.backOut]

def Link.orient (a : Link C) : Bool → Link C
  | false => a
  | true => a.rev

theorem Link.twice (a : Link C) (b : Bool) : (a.orient b).orient b = a := by
  cases b <;> rfl

theorem Link.ext {a b : Link C} (h : ∀ x, a.go x = b.go x) : a = b := by
  have f : a.go = b.go := funext h
  have g : a.back = b.back := by
    apply funext
    intro y
    have t := a.outBack (b.back y)
    rw [f, b.backOut] at t
    exact t
  cases a
  cases b
  cases f
  cases g
  rfl

abbrev Step (E : Type v) := E × Bool
abbrev Table (E : Type v) (C : Type u) := E → Link C

def walk (T : Table E C) : List (Step E) → Link C
  | [] => Link.unit
  | s :: w => ((T s.1).orient s.2).seq (walk T w)

theorem walk_eq (T U : Table E C) (w : List (Step E))
    (h : ∀ s ∈ w, T s.1 = U s.1) : walk T w = walk U w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hw := ih (fun s hs => h s (List.mem_cons_of_mem a hs))
    simp only [walk, hw, h a (by simp)]

structure Row (E : Type v) where
  pre : List (Step E)
  hole : E
  negative : Bool
  post : List (Step E)

def Row.closes (r : Row E) (T : Table E C) : Prop :=
  ∀ x, (walk T r.post).go (((T r.hole).orient r.negative).go ((walk T r.pre).go x)) = x

/-- Follow the reversed prefix, then the reversed suffix.
    A negative occurrence requires reversing this answer for forward storage. -/
def recover (T : Table E C) (r : Row E) : Link C :=
  ((walk T r.pre).rev.seq (walk T r.post).rev).orient r.negative

theorem detour (T : Table E C) (r : Row E) (valid : r.closes T) :
    recover T r = T r.hole := by
  have eq : (T r.hole).orient r.negative = (walk T r.pre).rev.seq (walk T r.post).rev := by
    apply Link.ext
    intro x
    have h := valid ((walk T r.pre).back x)
    rw [Link.backOut] at h
    have g := congrArg (walk T r.post).back h
    rw [Link.outBack] at g
    exact g
  unfold recover
  rw [← eq, Link.twice]

/-- Regardless of consistency, a detour never competes for the same target
    from distinct sources, and covers all targets. -/
theorem matching (T : Table E C) (r : Row E) :
    (∀ x y, (recover T r).go x = (recover T r).go y → x = y) ∧
    (∀ y, ∃ x, (recover T r).go x = y) := by
  constructor
  · intro x y h
    have k := congrArg (recover T r).back h
    rw [Link.outBack, Link.outBack] at k
    exact k
  · intro y
    exact ⟨(recover T r).back y, Link.backOut _ _⟩

/-- A complete dependency certificate. The hole is fresh, both side paths
    use known types only, and every type is known at termination. -/
inductive Plan (allowed : Row E → Prop) : (E → Prop) → List (Row E) → Prop where
  | done (k : E → Prop) (all : ∀ e, k e) : Plan allowed k []
  | add (k : E → Prop) (r : Row E) (rs : List (Row E))
      (rule : allowed r) (fresh : ¬ k r.hole)
      (left : ∀ s ∈ r.pre, k s.1) (right : ∀ s ∈ r.post, k s.1)
      (tail : Plan allowed (fun e => e = r.hole ∨ k e) rs) :
      Plan allowed k (r :: rs)

variable [DecidableEq E]

def fill (T : Table E C) (r : Row E) : Table E C :=
  fun e => if e = r.hole then recover T r else T e

def replay (T : Table E C) : List (Row E) → Table E C
  | [] => T
  | r :: rs => replay (fill T r) rs

/-- Unknown entries can have any initial defaults. The reference table
    is used only in the proposition and proof, never by replay. -/
theorem replay_eq {allowed : Row E → Prop} {k : E → Prop} {rs : List (Row E)}
    (p : Plan allowed k rs) (R : Table E C) (valid : ∀ r, allowed r → r.closes R)
    (T : Table E C) (agree : ∀ e, k e → T e = R e) : replay T rs = R := by
  induction p generalizing T with
  | done k all => exact funext (fun e => agree e (all e))
  | add k r rs rule _ left right _ ih =>
    change replay (fill T r) rs = R
    apply ih
    intro e he
    unfold fill
    split
    · next h =>
      subst e
      have a := walk_eq T R r.pre (fun s hs => agree s.1 (left s hs))
      have b := walk_eq T R r.post (fun s hs => agree s.1 (right s hs))
      calc
        recover T r = recover R r := by unfold recover; rw [a, b]
        _ = R r.hole := detour R r (valid r rule)
    · next h => exact agree e (he.resolve_left h)

theorem unique_completion {allowed : Row E → Prop} {k : E → Prop} {rs : List (Row E)}
    (p : Plan allowed k rs) (T U : Table E C)
    (ht : ∀ r, allowed r → r.closes T) (hu : ∀ r, allowed r → r.closes U)
    (agree : ∀ e, k e → T e = U e) : T = U := by
  exact (replay_eq p T ht T (fun _ _ => rfl)).symm.trans (replay_eq p U hu T agree)

#print axioms detour
#print axioms matching
#print axioms replay_eq
#print axioms unique_completion

/-- Positive orbit, including time zero. -/
def orbit (S : Link C) (x : C) : Nat → C
  | 0 => x
  | n+1 => S.go (orbit S x n)

/-- When a successor has a spanning forward orbit, one observed pair fixes
    a commuting matching everywhere, provided such a matching exists. -/
theorem copy_unique (S A B : Link C) (x : C)
    (spans : ∀ y, ∃ n, orbit S x n = y)
    (a : ∀ y, A.go (S.go y) = S.go (A.go y))
    (b : ∀ y, B.go (S.go y) = S.go (B.go y))
    (start : A.go x = B.go x) : A = B := by
  apply Link.ext
  intro y
  obtain ⟨n, rfl⟩ := spans y
  induction n with
  | zero => exact start
  | succ n ih => rw [orbit, a, b, ih]

#print axioms copy_unique
end Formation
