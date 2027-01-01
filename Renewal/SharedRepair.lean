module

public import Std

@[expose] public section

/- A finite formal core for the gap gas, using false for +1 and true for -1. -/
namespace Repair
def d (l r : Bool) : Bool := xor l r
def gate (l m r : Bool) : Bool := xor (d l m) r

theorem forced (F : Bool → Bool → Bool → Bool)
    (test : ∀ l m r, d (F l m r) r = d l m) : F = gate := by
  funext l m r
  have aux (a b c z : Bool) (h : d z c = d a b) : z = gate a b c := by
    revert h
    cases a <;> cases b <;> cases c <;> cases z <;> decide
  exact aux l m r (F l m r) (test l m r)

theorem transport (l m r : Bool) :
    (d l (gate l m r), d (gate l m r) r) = (d m r, d l m) := by
  cases l <;> cases m <;> cases r <;> decide

theorem reversible (l m r : Bool) : gate l (gate l m r) r = m := by
  cases l <;> cases m <;> cases r <;> decide

theorem changed (l m r : Bool) : d m (gate l m r) = d (d l m) (d m r) := by
  cases l <;> cases m <;> cases r <;> decide

theorem wrong_bit (l m r : Bool) :
    d l (!gate l m r) = !(d m r) ∧ d (!gate l m r) r = !(d l m) := by
  cases l <;> cases m <;> cases r <;> decide

def walk (x : Bool) (ds : List Bool) : Bool := ds.foldl d x

theorem complement (x : Bool) (ds : List Bool) :
    walk (!x) ds = !(walk x ds) := by
  induction ds generalizing x with
  | nil => rfl
  | cons a xs ih =>
    change walk (d (!x) a) xs = !(walk (d x a) xs)
    have hh : d (!x) a = !(d x a) := by cases x <;> cases a <;> decide
    rw [hh, ih]

theorem inside (x a : Bool) (ds : List Bool) :
    walk (d x (!a)) ds = !(walk (d x a) ds) := by
  have hh : d x (!a) = !(d x a) := by cases x <;> cases a <;> decide
  rw [hh, complement]

theorem outside (x a b : Bool) (ds : List Bool) :
    d (walk (d x (!a)) ds) (!b) = d (walk (d x a) ds) b := by
  rw [inside]
  have hh (u v : Bool) : d (!u) (!v) = d u v := by cases u <;> cases v <;> decide
  exact hh _ _
end Repair
