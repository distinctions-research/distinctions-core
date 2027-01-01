module

public import Std

@[expose] public section

/- Local involutions and an exact decoder for arbitrary odd populations. -/
namespace Distinctions.Observer.WitnessFormation
abbrev Pair := Bool × Bool
abbrev Row := Bool × Bool × Bool × Bool × Bool
def f (x y z a b : Bool) : Row :=
  let p := x ^^ y ^^ z
  (p ^^ b,p ^^ a ^^ b,p ^^ a,x ^^ y,y ^^ z)

def gate : Row → Row | (x,y,z,a,b) => f x y z a b
theorem involution : ∀ x y z a b : Bool,
    gate (f x y z a b) = (x,y,z,a,b) := by decide

theorem next (p y z : Bool) :
    f p y z false false =
      (p ^^ y ^^ z,p ^^ y ^^ z,p ^^ y ^^ z,p ^^ y,y ^^ z) := by cases p <;> cases y <;> cases z <;> rfl

def restore (x y b c : Bool) := (x ^^ c,y ^^ c,b ^^ c)
theorem reverseRestore : ∀ x y b c : Bool,
    (let (u,v,d) := restore x y b c
     restore u v d c) = (x,y,b) := by decide

def allxor (x : Bool) : List Pair → Bool
  | [] => x
  | (y,z)::ls => allxor (x ^^ y ^^ z) ls

/-- Record the prefix contrast a and the suffix correction h of each pair. -/
def book (p : Bool) : List Pair → List Pair
  | [] => []
  | (y,z)::ls =>
    (p ^^ y,p ^^ allxor (p ^^ y ^^ z) ls) :: book (p ^^ y ^^ z) ls

def offset : List Pair → Bool
  | [] => false
  | (_,b)::_ => b

def read (P : Bool) : List Pair → List Pair
  | [] => []
  | (a,b)::ls => (P ^^ a ^^ b,P ^^ a ^^ offset ls) :: read P ls

theorem bias (p : Bool) (ls : List Pair) :
    offset (book p ls) = (p ^^ allxor p ls) := by
  cases ls with
  | nil => cases p <;> rfl
  | cons r ls => cases r; rfl

theorem suffix_law : ∀ p y z P : Bool,
   restore (p ^^ y ^^ z) (p ^^ y ^^ z) (y ^^ z) ((p ^^ y ^^ z) ^^ P)
    = (P,P,p ^^ P) := by decide

theorem read_one : ∀ p y z P : Bool,
    (P ^^ (p ^^ y) ^^ (p ^^ P), P ^^ (p ^^ y) ^^ ((p ^^ y ^^ z) ^^ P)) =
    (y,z) := by decide

theorem recover (p : Bool) (ls : List Pair) :
    read (allxor p ls) (book p ls) = ls := by
  induction ls generalizing p with
  | nil => rfl
  | cons r ls ih =>
    obtain ⟨y,z⟩ := r
    rw [allxor,book,read,bias,read_one,ih]

theorem recover_first (p : Bool) (ls : List Pair) :
    (allxor p ls ^^ offset (book p ls)) = p := by
  rw [bias]
  generalize allxor p ls = w
  cases p <;> cases w <;> rfl

theorem book_length (p : Bool) (ls : List Pair) :
    (book p ls).length = ls.length := by
  induction ls generalizing p with
  | nil => rfl
  | cons a ls ih =>
    obtain ⟨y,z⟩ := a
    simp only [book,List.length_cons,ih]

def compress (u v e : Bool) := (u ^^ v,e,v)
def expand (u v e : Bool) := (u ^^ e,e,v)
theorem charge_roundtrip : ∀ u v e : Bool,
    (let (x,y,z) := compress u v e
     expand x y z) = (u,v,e) := by decide
theorem edge_read : ∀ parent child : Bool, (parent ^^ (child ^^ parent)) = child := by decide
end Distinctions.Observer.WitnessFormation
