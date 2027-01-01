module

public import Std

@[expose] public section

/- Constructive part of One Bit for a Whole Past. No axioms beyond Lean Std.
   Local service, uniqueness in a normalized frame and every finite tape length.
   The entropy converse and classification of noisy codes are separate written proofs. -/
namespace MovingCut

def step (u v : Bool) := (v, u ^^ v)
def back (l r : Bool) := (l ^^ r,l)
def runOn (p : Bool × Bool) := step p.1 p.2
theorem inverse (u v : Bool) : back (step u v).1 (step u v).2 = (u,v) := by
  cases u <;> cases v <;> rfl
theorem inverseOther (l r : Bool) : step (back l r).1 (back l r).2 = (l,r) := by
  cases l <;> cases r <;> rfl
theorem periodThree (p : Bool × Bool) : runOn (runOn (runOn p)) = p := by
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> rfl

theorem force (L R : Bool → Bool → Bool)
    (old : ∀ u v, L u v ^^ R u v = u)
    (both : ∀ u, R u false ≠ R u true)
    (link : ∃ v, R false v ≠ R true v)
    (frame : R false false = false) :
    ∀ u v, (L u v,R u v) = step u v := by
  have a := both false
  have b := both true
  have c : R false true = true := by
    rw [frame] at a
    cases h : R false true <;> simp_all
  have d : R true false = true := by
    rcases link with ⟨v,h⟩
    cases e : R true false
    · cases f : R true true <;> cases v <;> simp_all
    · rfl
  have e : R true true = false := by
    rw [d] at b
    cases h : R true true <;> simp_all
  intro u v
  have k := old u v
  cases u <;> cases v <;> simp_all [step]

def retry (u v a b : Bool) :=
  let d := u ^^ v
  let x := u ^^ a
  let y := a ^^ d
  (x,b,y,d ^^ b)

def record (u v a b f g : Bool) :=
  let (x,z,s,t) := retry u v a b
  (x ^^ (s ^^ f), z ^^ (t ^^ g))

theorem actualMotion (u v a b f g : Bool) :
    record u v a b f g = (u ^^ (a ^^ ((a ^^ (u ^^ v)) ^^ f)),
      b ^^ (((u ^^ v) ^^ b) ^^ g)) := by
  cases u <;> cases v <;> cases a <;> cases b <;> cases f <;> cases g <;> rfl

theorem ordinary (u v a b : Bool) : record u v a b false false = step u v := by
  cases u <;> cases v <;> cases a <;> cases b <;> rfl

theorem completeJob (u v a : Bool) : (a ^^ (!(u ^^ v))) ^^ (u ^^ v) = (!a) := by
  cases u <;> cases v <;> cases a <;> rfl

def parity : List Bool → Bool
  | [] => false
  | x :: xs => x ^^ parity xs

def chain (u : Bool) : List Bool → List Bool
  | [] => [u]
  | x :: xs => (u ^^ x) :: chain x xs

def walk (u : Bool) : List Bool → List Bool
  | [] => [u]
  | v :: vs => v :: walk (u ^^ v) vs

def events (u : Bool) : List Bool → List Bool
  | [] => []
  | v :: vs => (u ^^ v) :: events (u ^^ v) vs

theorem realize (u : Bool) (xs : List Bool) : walk u xs = chain u (events u xs) := by
  induction xs generalizing u with
  | nil => rfl
  | cons v vs ih =>
    have same : (u ^^ (u ^^ v)) = v := by cases u <;> cases v <;> rfl
    simp only [walk, chain, events, same, ih (u ^^ v)]

theorem charge (u : Bool) (xs : List Bool) : parity (chain u xs) = u := by
  induction xs generalizing u with
  | nil => cases u <;> rfl
  | cons v vs ih =>
    simp only [chain,parity,ih v]
    cases u <;> cases v <;> rfl

theorem add (xs ys : List Bool) : parity (xs ++ ys) = (parity xs ^^ parity ys) := by
  induction xs with
  | nil => simp [parity]
  | cons v vs ih =>
    simp only [List.cons_append,parity,ih]
    cases v <;> cases parity vs <;> cases parity ys <;> rfl

theorem twoReadings (u x : Bool) (before after : List Bool) :
    ∃ left right, chain u (before ++ x :: after) = left ++ right ∧
    parity left = (u ^^ x) ∧ parity right = x := by
  induction before generalizing u with
  | nil => exact ⟨[u ^^ x], chain x after, rfl, by cases u <;> cases x <;> rfl, charge x after⟩
  | cons v vs ih =>
    obtain ⟨l,r,e,s,t⟩ := ih v
    refine ⟨(u ^^ v) :: l, r, ?_, ?_, t⟩
    · simp only [List.cons_append,chain,e]
    · simp only [parity,s]
      cases u <;> cases v <;> cases x <;> rfl

theorem neutral (xs ys : List Bool) (h : parity (xs ++ ys) = false) :
    parity xs = parity ys := by
  rw [add] at h
  cases e : parity xs <;> cases f : parity ys <;> simp_all

end MovingCut
