module

public import TrafficRenewal

@[expose] public section

/-!
# From a realized path to the stock correction

An event records a paired channel and the observed direction. A list of
distinct labels may distinguish times or protocols as well as endpoints.
Counting all visits gives the signed current used in Traffic. The score
of a vertex gradient telescopes along each path. In particular a closed
path satisfies the stock condition for every potential.

This theorem is deterministic. Empirical flux asymmetry on one finite
sample can arise by fluctuation, including at equilibrium.
-/
namespace Traffic.Path
open Seed
variable {α V : Type} [DecidableEq α]

structure Event (α : Type) where
  label : α
  forward : Bool

def credit (d : α → Int) (a : Event α) :=
  if a.forward then d a.label else -d a.label

def count : List (Event α) → Table α
  | [] => ⟨fun _ => 0, fun _ => 0⟩
  | a::as =>
    ⟨fun x => (count as).forward x + if x = a.label ∧ a.forward then 1 else 0,
     fun x => (count as).backward x + if x = a.label ∧ ¬ a.forward then 1 else 0⟩

theorem add_event (as : List (Event α)) (a : Event α) (d : α → Int) (x : α) :
    (count (a::as)).flow x * d x =
      (count as).flow x * d x + if x = a.label then credit d a else 0 := by
  rcases a with ⟨y,b⟩
  by_cases h : x = y <;> cases b <;>
    simp [count,Table.flow,credit,h,Int.sub_mul,Int.add_mul] <;> omega

theorem point_sum (xs : List α) (y : α) (z : Int) (nd : xs.Nodup) :
    S xs (fun x => if x = y then z else 0) = if y ∈ xs then z else 0 := by
  induction xs with
  | nil => simp [S]
  | cons x xs ih =>
    obtain ⟨p,t⟩ := List.nodup_cons.mp nd
    rw [sum_cons,ih t]
    by_cases h : x = y
    · subst x; simp [p]
    · simp [h,Ne.symm h]

/-- Collating the paired frequencies agrees with adding the credit of
each traversal. The table includes every visited channel exactly once. -/
theorem count_signed (as : List (Event α)) (xs : List α) (nd : xs.Nodup)
    (full : ∀ a ∈ as, a.label ∈ xs) (d : α → Int) :
    (count as).signed xs d = S as (credit d) := by
  induction as with
  | nil =>
    simp only [Table.signed,Table.flow,count,Int.natCast_zero,Int.sub_self,
      Int.zero_mul,sum_const,Int.mul_zero]
    rfl
  | cons a as ih =>
    have k := ih (fun i hi => full i (List.mem_cons_of_mem _ hi))
    unfold Table.signed at *
    simp only [add_event,sum_add,point_sum xs _ _ nd,ite_eq_left (full _ List.mem_cons_self),
      k,sum_cons]
    omega

def beginAt (edge : α → Edge V) (a : Event α) :=
  if a.forward then (edge a.label).source else (edge a.label).target

def endAt (edge : α → Edge V) (a : Event α) :=
  if a.forward then (edge a.label).target else (edge a.label).source

/-- Each event starts where its predecessor finished. -/
inductive Walk (edge : α → Edge V) : V → List (Event α) → V → Prop
  | stay (u : V) : Walk edge u [] u
  | next (a : Event α) {as : List (Event α)} {v : V} (tail : Walk edge (endAt edge a) as v) :
      Walk edge (beginAt edge a) (a::as) v

def change (edge : α → Edge V) (f : V → Int) (x : α) := grad f (edge x)

omit [DecidableEq α] in
theorem gradient_sum {edge : α → Edge V} {as : List (Event α)} {u v : V}
    (path : Walk edge u as v) (f : V → Int) :
    S as (credit (change edge f)) = f v - f u := by
  induction path with
  | stay => simp [S]
  | next a _ ih =>
    rw [sum_cons,ih]
    rcases a with ⟨x,b⟩
    cases b <;> simp [credit,change,beginAt,endAt,grad] <;> omega

/-- Adjusting a detector by the change of stored material adds only
the endpoint difference. This bound uses the actual trajectory counts,
including repeated crossings in opposite directions. -/
theorem path_budget {edge : α → Edge V} {as : List (Event α)} {u v : V}
    (path : Walk edge u as v) (xs : List α) (nd : xs.Nodup)
    (full : ∀ a ∈ as, a.label ∈ xs) {q : Int} {r : α → Int}
    (exactCounts : (count as).Exact xs q r) (d : α → Int) (k : Int) (f : V → Int) :
    sq (q * (k * S as (credit d) + (f v - f u))) ≤
      (count as).load xs (fun x => k*d x + change edge f x) * (count as).cost xs r := by
  have b := (count as).signed_limit exactCounts (fun x => k*d x + change edge f x)
  rwa [Table.combine_credit,count_signed as xs nd full,
    count_signed as xs nd full,gradient_sum path] at b

end Traffic.Path
