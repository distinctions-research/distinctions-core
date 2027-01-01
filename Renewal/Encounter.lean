module

public import Std

@[expose] public section

/-!
# A finite run cap at a meeting

The scanner remembers the number of zeros since the last one. A
missing previous one exempts the initial run. A final run has no
closing test. The reflected complement checks internal one runs.
-/
namespace BoundedEncounter
abbrev Word := List Bool
def mirror (l : Word) := l.reverse.map (!·)
def bump (s : Option Nat) := s.map Nat.succ
def pass (h : Nat) : Option Nat → Prop
  | none => True
  | some k => k ≤ h

def lag : Word → Option Nat
  | [] => none
  | true::_ => some 0
  | false::l => bump (lag l)

def scan (h : Nat) : Option Nat → Word → Prop
  | _, [] => True
  | s, true::l => pass h s ∧ scan h (some 0) l
  | s, false::l => scan h (bump s) l

def legal (h : Nat) (w : Word) := scan h none w ∧ scan h none (mirror w)
def meet (l r : Word) := l ++ false :: true :: r
def down (l r : Word) := l ++ true :: false :: r

theorem twice (l : Word) : mirror (mirror l) = l := by
  simp [mirror,List.map_reverse,Function.comp_def]

theorem reflect (l r : Word) : mirror (meet l r) = meet (mirror r) (mirror l) ∧
    mirror (down l r) = down (mirror r) (mirror l) := by
  simp [mirror,meet,down]

theorem symmetry (h : Nat) (w : Word) : legal h (mirror w) ↔ legal h w := by
  rw [legal,legal,twice,and_comm]

theorem join (h : Nat) (l r : Word) :
    scan h none (l ++ r) ↔ scan h none l ∧ scan h (lag l.reverse) r := by
  rw [← List.reverse_reverse l]
  generalize l.reverse = z
  induction z generalizing r with
  | nil => simp [lag,scan]
  | cons x z ih =>
    rw [List.reverse_cons,List.append_assoc,ih,ih,List.reverse_append]
    cases x <;> simp [scan,lag,and_assoc]

theorem cap {h : Nat} {l r : Word} (ok : scan h none (meet l r)) :
    pass h (bump (lag l.reverse)) :=
  ((join _ _ _).mp ok).2.1

/-- A pure prefix with one hidden opposite would need at least h+1
zeros when the inspected boundary zero is included. -/
theorem detect (h : Nat) (w : Word)
    (ok : pass h (bump (lag w))) (seen : true ∉ w.take h) : true ∉ w := by
  induction h generalizing w with
  | zero =>
    induction w with
    | nil => simp
    | cons x w ih =>
      cases x with
      | true => simp [lag,bump,pass] at ok
      | false =>
        simp only [lag] at ok
        simp only [List.mem_cons,Bool.true_eq_false,false_or]
        refine ih ?_ (by simp)
        cases q : lag w <;> simp [q,bump,pass] at ok ⊢ <;> omega
  | succ h ih =>
    cases w with
    | nil => simp
    | cons x w =>
      cases x with
      | true => simp at seen
      | false =>
        simp only [List.mem_cons,Bool.true_eq_false,false_or]
        refine ih w ?_ (by simpa using seen)
        rw [lag] at ok
        cases q : lag w <;> simp [q,bump,pass] at ok ⊢ <;> omega


theorem recognition {h : Nat} {l r : Word} (ok : legal h (meet l r)) :
    (true ∉ l.reverse.take h ∧ false ∉ r.take h) ↔
      (true ∉ l ∧ false ∉ r) := by
  have q := ok.2
  rw [(reflect _ _).1] at q
  constructor
  · rintro ⟨a,b⟩
    have left := detect h _ (cap ok.1) a
    have right := detect h _ (cap q) (by simpa [mirror,List.map_reverse,← List.map_take] using b)
    exact ⟨by simpa using left, by simpa [mirror] using right⟩
  · rintro ⟨a,b⟩
    refine ⟨fun e => a ?_, fun e => b (List.mem_of_mem_take e)⟩
    exact List.mem_reverse.mp (List.mem_of_mem_take e)

theorem lower {h i j : Nat} (q : i ≤ j) (r : Word)
    (ok : scan h (some j) r) : scan h (some i) r := by
  induction r generalizing i j with
  | nil => trivial
  | cons a r ih =>
    cases a with
    | true =>
      simp only [scan,pass] at *
      exact ⟨Nat.le_trans q ok.1,ok.2⟩
    | false => exact ih (Nat.succ_le_succ q) ok

def clear (h : Nat) (l : Word) := pass h (bump (lag l.reverse))

theorem guard {h : Nat} {l r : Word} (ok : scan h none (down l r)) :
    scan h none (meet l r) ↔ clear h l := by
  refine ⟨cap,?_⟩
  intro good
  have e := (join _ _ _).mp ok
  exact (join _ _ _).mpr ⟨e.1,good,lower (Nat.zero_le 1) r e.2.2⟩

theorem swap_iff {h : Nat} {l r : Word} (ok : legal h (down l r)) :
    legal h (meet l r) ↔ clear h l ∧ clear h (mirror r) := by
  have e := ok.2
  rw [(reflect _ _).2] at e
  rw [legal,(reflect _ _).1,guard ok.1,guard e]

end BoundedEncounter
