module

public import Distinctions.Observer.RallyTransfer
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

/-!
# What survives conditioning on the old residents?

The two-particle involution alone would not make one outgoing key uniform
with the other input fixed. Here that stronger property holds. We lift it
first across an arbitrary strip of old particles, then through three strips
with the old particles updated between them. Signs may be fixed throughout.
-/

namespace Distinctions.Observer.RallyTransfer

open Finset

/-- This test includes the input and output of the visitor, for every sign assignment. -/
def serves (a b x : Key) : Prop :=
  ∀ i j u : Bool, visit (a,i) (b,j) (x,u) = ((a,i),(b,j),(x,u ^^ (i ^^ j)))

private theorem fixed_second : ∀ a x : Key,
    (keys a x).1 = a → (keys a x).2 = x := by decide

private theorem sign_test : ∀ s t : Op,
    (∀ i j u : Bool,
      ((s.act (i,u)).1, t.act (j,(s.act (i,u)).2)) = (i,j,u ^^ (i ^^ j))) →
      s = .right ∧ t = .right := by
  intro s t
  cases s <;> cases t <;> decide

private theorem right_key : ∀ a x : Key,
    (keys a x).1 = a → op a x = .right → tau a = false ∧ x = xor a 2 := by decide

/-- No other keys implement the two-contact service. -/
theorem serves_iff (a b x : Key) :
    serves a b x ↔ a = b ∧ tau a = false ∧ x = xor a 2 := by
  constructor
  · intro hs
    have ha : (keys a x).1 = a := congrArg (fun r => r.1.1) (hs false false false)
    have hx := fixed_second a x ha
    have hb : (keys b (keys a x).2).1 = b :=
      congrArg (fun r => r.2.1.1) (hs false false false)
    obtain ⟨s,t⟩ := sign_test (op a x) (op b (keys a x).2)
      (fun i j u => congrArg (fun r => (r.1.2,r.2.1.2,r.2.2.2)) (hs i j u))
    rw [hx] at hb t
    obtain ⟨h,y⟩ := right_key a x ha s
    have undo : ∀ k : Key, xor (xor k 2) 2 = k := by decide
    exact ⟨by rw [← undo a, ← undo b, ← y, ← (right_key b x hb t).2],h,y⟩
  · rintro ⟨rfl,h,rfl⟩
    exact service _ h

private def back (k x : Key) : Key :=
  xor k (p (p (p (xor k x))))

/-- Holding the resident fixed gives a permutation on the visitor key alone. -/
def oneContact (k : Key) : Equiv.Perm Key where
  toFun x := (keys k x).2
  invFun := back k
  left_inv := (show ∀ a b : Key, back a (keys a b).2 = b by decide) k
  right_inv := (show ∀ a b : Key, (keys a (back a b)).2 = b by decide) k

/-- A fresh particle crosses each older output, updating those particles too. -/
def sweep : List Particle → Particle → List Particle × Particle
  | [], x => ([],x)
  | a :: tail, x =>
    let q := gate a x
    let t := sweep tail q.2
    (q.1 :: t.1,t.2)

def path : List Particle → Equiv.Perm Key
  | [] => Equiv.refl _
  | a :: tail => (oneContact a.1).trans (path tail)

theorem sweep_key (h : List Particle) (x : Particle) :
    (sweep h x).2.1 = path h x.1 := by
  induction h generalizing x with
  | nil => rfl
  | cons a tail ih => exact ih (gate a x).2

abbrev Triple := Key × Key × Key

/-- Output particles after three successive strips. Each strip uses the
actual resident output of the preceding one. -/
def arrive (h : List Particle) (v : Visitors) (u : Triple) : List Particle × Departures :=
  let x := sweep h (u.1,v.1)
  let y := sweep x.1 (u.2.1,v.2.1)
  let z := sweep y.1 (u.2.2,v.2.2)
  (z.1,x.2,y.2,z.2)

def readKeys (d : Departures) : Triple := (d.1.1,d.2.1.1,d.2.2.1)

/-- Invert in encounter order. Once the first incident key is recovered,
the updated strip for the second key is known, and similarly for the third. -/
def triangle (h : List Particle) (v : Visitors) : Equiv.Perm Triple :=
  (path h).prodShear fun x =>
    let h₁ := (sweep h (x,v.1)).1
    (path h₁).prodShear fun y => path (sweep h₁ (y,v.2.1)).1

theorem arrive_keys (h : List Particle) (v : Visitors) (u : Triple) :
    readKeys (arrive h v u).2 = triangle h v u := by
  simp only [arrive,readKeys,sweep_key]
  rfl

/-- The finite law for every statistic of the outgoing keys. -/
theorem triangular_law {M : Type*} [AddCommMonoid M]
    (h : List Particle) (v : Visitors) (f : Triple → M) :
    ∑ u : Triple, f (readKeys (arrive h v u).2) = ∑ u : Triple, f u := by
  simp only [arrive_keys]
  exact Equiv.sum_comp (triangle h v) f

/-- Apply the same strip calculation to the two residents of the six-contact circuit. -/
theorem arrive_pair (a b : Particle) (v : Visitors) (u : Triple) :
    (arrive [a,b] v u).2 =
    (run a b (u.1,v.1) (u.2.1,v.2.1) (u.2.2,v.2.2)).2.2 := by rfl

def working (u : Triple) : Bool :=
  u.2.1 == u.2.2 && !tau u.2.1

theorem working_iff (u : Triple) :
    working u = true ↔ ∃ x, serves u.2.1 u.2.2 x := by
  simp [working, serves_iff]

/-- Exactly 32 of 512 incident key triples give a working last pair,
even after fixing *every* old particle and all the incident signs. -/
theorem working_count (h : List Particle) (v : Visitors) :
    #{u : Triple | working (readKeys (arrive h v u).2)} = 32 := by
  rw [card_filter, triangular_law h v (fun u => if working u then (1 : ℕ) else 0)]
  have count : #{p : Key × Key | p.1 == p.2 && !tau p.1} = 4 := by decide
  rw [Fintype.sum_prod_type]
  have each (x : Key) : (∑ y : Key × Key, if working (x,y) then 1 else 0) = (4 : ℕ) := by
    rw [card_filter] at count
    exact count
  simp only [each, sum_const, card_univ, Fintype.card_fin]
  rfl

end Distinctions.Observer.RallyTransfer
