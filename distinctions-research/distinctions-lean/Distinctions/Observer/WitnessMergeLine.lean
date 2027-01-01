module

public import Std

@[expose] public section

/-!
# A reversible triangular sweep and its permutation

The proof treats a payload as an arbitrary object. It does
not use decidable equality on payloads or inspect their contents. The FIFO
argument at the end uses distinct job names for external accounting only.

-/

namespace Distinctions.Observer.WitnessMerge.Line

variable {α : Type}

abbrev Cell (α : Type) := Bool × α

/-- An adjacent gate swaps controls, routing the targets by the right control. -/
def cross (l r : Cell α) : Cell α × Cell α :=
  if r.1 then (r, l) else ((r.1, l.2), (l.1, r.2))

/-- The inverse reads the left control. -/
def uncross (l r : Cell α) : Cell α × Cell α :=
  if l.1 then (r, l) else ((r.1, l.2), (l.1, r.2))

theorem cancelCross (l r : Cell α) :
    uncross (cross l r).1 (cross l r).2 = (l, r) ∧
    cross (uncross l r).1 (uncross l r).2 = (l, r) := by
  rcases l with ⟨u, a⟩
  rcases r with ⟨v, b⟩
  cases u <;> cases v <;> exact ⟨rfl, rfl⟩

/-- revPre is the completed prefix listed from the near end back to the start.
The right output stays in place. The left output goes one step to the left.
The resulting list is in ordinary left-to-right order. -/
def row : List (Cell α) → Cell α → List (Cell α)
  | [], r => [r]
  | l :: ls, r => row ls (cross l r).1 ++ [(cross l r).2]

def ctl (xs : List (Cell α)) := xs.map Prod.fst
def payload (xs : List (Cell α)) := xs.map Prod.snd

theorem row_ctl (xs : List (Cell α)) (r : Cell α) :
    ctl (row xs r) = r.1 :: (ctl xs).reverse := by
  unfold ctl
  induction xs generalizing r with
  | nil => rfl
  | cons l ls ih =>
    rcases r with ⟨v,b⟩
    cases v <;> simp [row, ih, cross]

theorem row_payload (xs : List (Cell α)) (r : Cell α) :
    payload (row xs r) =
      if r.1 then r.2 :: (payload xs).reverse else (payload xs).reverse ++ [r.2] := by
  unfold payload
  induction xs generalizing r with
  | nil => cases r.1 <;> simp [row, *]
  | cons l ls ih =>
    rcases r with ⟨v,b⟩
    cases v <;> simp [row, ih, cross]

/-- Traverse the original cells in forward order, inserting just one new
cell at a time. List reversal here indexes the leftward traversal. -/
def triangleRev : List (Cell α) → List (Cell α)
  | [] => []
  | r :: rs => row (triangleRev rs).reverse r

def triangle (xs : List (Cell α)) := triangleRev xs.reverse
def keep (b : Bool) (xs : List (Cell α)) :=
  payload (xs.filter (fun a => a.1 == b))

theorem triangleRev_ctl (rs : List (Cell α)) :
    ctl (triangleRev rs) = ctl rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [triangleRev, row_ctl]
    simp [ctl] at ih ⊢
    exact ih

theorem triangleRev_payload (rs : List (Cell α)) :
    payload (triangleRev rs) = keep true rs ++ (keep false rs).reverse := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [triangleRev, row_payload]
    rcases r with ⟨v,b⟩
    unfold keep payload at ih
    cases v <;> simp [keep, payload, ih]

/-- Every control is reversed. Marked targets come first in descending
input order, followed by unmarked targets in ascending input order. -/
theorem triangle_law (xs : List (Cell α)) :
    ctl (triangle xs) = (ctl xs).reverse ∧
    payload (triangle xs) = (keep true xs).reverse ++ keep false xs := by
  unfold triangle
  rw [triangleRev_ctl, triangleRev_payload]
  simp [ctl, keep, payload]

/-- Undo a row, this time walking from left to right. -/
def peel : List (Cell α) → Cell α → List (Cell α)
  | [], l => [l]
  | r :: rs, l => (uncross l r).1 :: peel rs (uncross l r).2

def unrow : List (Cell α) → List (Cell α)
  | [] => []
  | l :: ls => peel ls l

theorem unrow_append (xs : List (Cell α)) (r : Cell α) (tail : List (Cell α)) :
    unrow (row xs r ++ tail) = xs.reverse ++ peel tail r := by
  induction xs generalizing r tail with
  | nil => rfl
  | cons l ls ih =>
    rw [row, List.append_assoc, ih]
    simp [peel, (cancelCross l r).1]

theorem unrow_row (xs : List (Cell α)) (r : Cell α) :
    unrow (row xs r) = xs.reverse ++ [r] := by
  simpa [peel] using unrow_append xs r []

/-- At each step the restored final cell is parked and the remaining
prefix is undone recursively. The number of steps is the array length. -/
def undoRev : Nat → List (Cell α) → List (Cell α)
  | 0, _ => []
  | n+1, ys =>
      match (unrow ys).reverse with
      | [] => []
      | r :: rs => r :: undoRev n rs.reverse

def undo (ys : List (Cell α)) := (undoRev ys.length ys).reverse

theorem undoRev_triangleRev (rs : List (Cell α)) :
    undoRev rs.length (triangleRev rs) = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp [triangleRev, undoRev, unrow_row, ih]

theorem triangle_length (xs : List (Cell α)) :
    (triangle xs).length = xs.length := by
  have h := congrArg List.length (triangle_law xs).1
  simpa [ctl] using h

theorem undo_triangle (xs : List (Cell α)) :
    undo (triangle xs) = xs := by
  rw [undo, triangle_length, triangle]
  have t := undoRev_triangleRev xs.reverse
  rw [List.length_reverse] at t
  rw [t, List.reverse_reverse]

/-- Prepending one further neighbor at the leftmost end. -/
def attach (l : Cell α) : List (Cell α) → List (Cell α)
  | [] => [l]
  | r :: rs => (cross l r).1 :: (cross l r).2 :: rs

theorem row_length (xs : List (Cell α)) (r : Cell α) :
    (row xs r).length = xs.length + 1 := by
  have h := congrArg List.length (row_ctl xs r)
  simpa [ctl] using h

theorem row_snoc (xs : List (Cell α)) (l r : Cell α) :
    row (xs ++ [l]) r = attach l (row xs r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, row, ih, row]
    have h := row_length xs (cross a r).1
    cases hg : row xs (cross a r).1 with
    | nil => rw [hg] at h; simp at h
    | cons _ _ => rfl

theorem row_peel (rs : List (Cell α)) (l : Cell α) :
    ∃ (r : Cell α) (xs : List (Cell α)),
      peel rs l = xs ++ [r] ∧ row xs.reverse r = l :: rs := by
  induction rs generalizing l with
  | nil => exact ⟨l, [], rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨d, xs, h, k⟩ := ih (uncross l r).2
    refine ⟨d, (uncross l r).1 :: xs, ?_, ?_⟩
    · rw [peel, h]; rfl
    · rw [List.reverse_cons, row_snoc, k]
      simp [attach, (cancelCross l r).2]

theorem triangleRev_undoRev (ys : List (Cell α)) (n : Nat)
    (h : ys.length = n) : triangleRev (undoRev n ys) = ys := by
  induction n generalizing ys with
  | zero =>
    have hn : ys = [] := by simpa using h
    rw [hn]; rfl
  | succ n ih =>
    cases ys with
    | nil => simp at h
    | cons l rs =>
      obtain ⟨r, xs, he, hr⟩ := row_peel rs l
      have len := row_length xs.reverse r
      rw [hr, h, List.length_reverse] at len
      have le : xs.length = n := by omega
      simp [undoRev, unrow, he, triangleRev, ih xs le, hr]

theorem triangle_undo (ys : List (Cell α)) :
    triangle (undo ys) = ys := by
  rw [triangle, undo, List.reverse_reverse]
  exact triangleRev_undoRev ys ys.length rfl

section Schedule

/-- Serial row i executes the edges i-1, i-2, ..., 1 in that order.
Coordinates for both the rows and edges start at one. -/
def serial (n i j : Nat) : Prop := 1 ≤ j ∧ j < i ∧ i ≤ n

def layer (i j : Nat) := 2*i - j - 2

/-- The parallel schedule in one-based edge coordinates. -/
def parallel (n t j : Nat) : Prop :=
  1 ≤ t ∧ t < 2*n-2 ∧ 1 ≤ j ∧ j ≤ t ∧ j ≤ 2*n-2-t ∧ (t-j)%2 = 0

/-- Each scheduled edge at each date corresponds to exactly one serial
crossing, and every serial crossing has a valid parallel date. -/
theorem parallel_iff (n t j : Nat) :
    parallel n t j ↔ ∃ i, serial n i j ∧ layer i j = t := by
  unfold parallel serial layer
  constructor
  · intro h
    exact ⟨(t+j+2)/2, by omega⟩
  · rintro ⟨i,h⟩
    omega

theorem schedule_unique {n i k j : Nat} (a : serial n i j)
    (b : serial n k j) (same : layer i j = layer k j) : i = k := by
  unfold serial layer at *
  omega

/-- Overlapping crossings follow the same order in both descriptions. -/
theorem dependencies {n i j k l : Nat} (a : serial n i j) (b : serial n k l)
    (earlier : i < k ∨ (i = k ∧ l < j))
    (overlap : j ≤ l+1 ∧ l ≤ j+1) : layer i j < layer k l := by
  unfold serial layer at *
  omega

theorem parallel_disjoint {n t j k : Nat} (a : parallel n t j)
    (b : parallel n t k) (distinct : j ≠ k) : j+1 < k ∨ k+1 < j := by
  unfold parallel at *
  omega

/-- Extend a finite array by arbitrary outside cells. No legal edge
uses them. Each crossing overwrites only its two occupied sites. -/
def gate (j : Nat) (z : Nat → Cell α) (k : Nat) : Cell α :=
  if k = j then (cross (z j) (z (j+1))).1
  else if k = j+1 then (cross (z j) (z (j+1))).2 else z k

theorem off_edge (z : Nat → Cell α) {j k : Nat} (h : k < j ∨ j+1 < k) :
    gate j z k = z k := by
  simp [gate, show k ≠ j by omega, show k ≠ j+1 by omega]

theorem commute (z : Nat → Cell α) {j k : Nat} (h : j+1 < k ∨ k+1 < j) :
    gate j (gate k z) = gate k (gate j z) := by
  funext m
  by_cases firstEdge : m = j ∨ m = j+1
  · rw [off_edge (gate j z) (k:=m) (j:=k) (by omega)]
    rcases firstEdge with eq | eq <;>
      simp [eq, gate, show j ≠ k by omega, show j ≠ k+1 by omega,
        show j+1 ≠ k by omega]
  · rw [off_edge (gate k z) (k:=m) (j:=j) (by omega)]
    by_cases secondEdge : m = k ∨ m = k+1
    · rcases secondEdge with eq | eq <;>
        simp [eq, gate, show k ≠ j by omega, show k ≠ j+1 by omega,
          show k+1 ≠ j by omega]
    · rw [off_edge z (k:=m) (j:=k) (by omega),
          off_edge (gate j z) (k:=m) (j:=k) (by omega), off_edge z (by omega)]

end Schedule

section FIFO

variable {Job : Type} [DecidableEq Job]

/-- The list used on the right may contain repetitions. -/
theorem length_le_of_nodup_subset {a b : List Job} (nd : a.Nodup)
    (sub : a ⊆ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    obtain ⟨no, nd'⟩ := List.nodup_cons.mp nd
    have has : x ∈ b := sub (by simp)
    have h : a ⊆ b.erase x := by
      intro y hy
      have ne : y ≠ x := by
        intro e
        exact no (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hy]))
    have bd := ih nd' h
    rw [List.length_erase_of_mem has] at bd
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp has
    simp only [List.length_append, List.length_cons] at bd ⊢
    omega

/-- Exactly n output dates starting at t, each with a single departing job. -/
def departures (out : Nat → Job) (t n : Nat) :=
  (List.range n).map (fun d => out (t+d))

/-- One-sided coverage and capacity alone prohibit serving an outsider. -/
theorem no_outsider {cut : List Job} {out : Nat → Job} {t n : Nat}
    (count : cut.length = n) (nd : cut.Nodup)
    (covered : cut ⊆ departures out t n)
    {j : Job} (absent : j ∉ cut) :
    j ∉ departures out t n := by
  intro sent
  have sub : j :: cut ⊆ departures out t n := by
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · exact h.symm ▸ sent
    · exact covered h
  have b := length_le_of_nodup_subset (List.nodup_cons.mpr ⟨absent, nd⟩) sub
  simp [count, departures] at b
  omega

/-- Only two consecutive windows are needed. A fresh replacement enters at
transaction t after its departure. Its first departure is exactly t+n. -/
theorem fifo_two_cuts {before after : List Job} {out : Nat → Job}
    {t n : Nat} {j : Job} (count : before.length = n) (nd : before.Nodup)
    (old : before ⊆ departures out t n)
    (next : after ⊆ departures out (t+1) n)
    (fresh : j ∉ before) (enters : j ∈ after) :
    out (t+n) = j ∧ ∀ d, d < n → out (t+d) ≠ j := by
  have absent := no_outsider count nd old fresh
  have no : ∀ d, d < n → out (t+d) ≠ j := by
    intro d small eq
    exact absent (List.mem_map.mpr ⟨d, List.mem_range.mpr small, eq⟩)
  refine ⟨?_, no⟩
  obtain ⟨d, range, hit⟩ := List.mem_map.mp (next enters)
  have lt := List.mem_range.mp range
  change out (t+1+d) = j at hit
  by_cases early : d+1 < n
  · have e : out (t+(d+1)) = j := by rw [show t+(d+1) = t+1+d by omega, hit]
    exact False.elim (no (d+1) early e)
  · rw [show t+n = t+1+d by omega, hit]

/-- A global delay-line characterization, with arrival indexed by the
transaction in which the replacement is received. -/
theorem fifo (n : Nat) (cut : Nat → List Job) (out incoming : Nat → Job)
    (count : ∀ t, (cut t).length = n) (nd : ∀ t, (cut t).Nodup)
    (coverage : ∀ t, cut t ⊆ departures out t n)
    (fresh : ∀ t, incoming t ∉ cut t) (arrive : ∀ t, incoming t ∈ cut (t+1)) :
    ∀ t, out (t+n) = incoming t ∧ ∀ d, d < n → out (t+d) ≠ incoming t := by
  intro t
  exact fifo_two_cuts (count t) (nd t) (coverage t) (coverage (t+1)) (fresh t) (arrive t)

end FIFO

end Distinctions.Observer.WitnessMerge.Line
