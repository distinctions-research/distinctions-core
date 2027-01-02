module

public import Std

@[expose] public section

namespace Distinctions.C28.Strangers
abbrev Word := Bool × Bool × Bool

def encode (x a b : Bool) : Word := (x ^^ a,x ^^ b,x ^^ a ^^ b)
def flip (v : Word) : Word := (!v.1,!v.2.1,!v.2.2)
def decode (v : Word) : Word :=
  let x := v.1 ^^ v.2.1 ^^ v.2.2
  (x,v.1 ^^ x,v.2.1 ^^ x)

theorem inverse (x a b : Bool) : decode (encode x a b) = (x,a,b) := by
  cases x <;> cases a <;> cases b <;> decide

theorem X_cubes (x a b : Bool) : encode (!x) a b = flip (encode x a b) := by
  cases x <;> cases a <;> cases b <;> decide

theorem Z_cubes (x a b : Bool) :
    let v := encode x a b
    (v.1 ^^ v.2.1 ^^ v.2.2) = x := by
  cases x <;> cases a <;> cases b <;> decide

def parity : List Bool → Bool
 | [] => false
 | b :: l => b ^^ parity l

theorem anon {L R : List Bool} (h : L.Perm R) : parity L = parity R := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [parity,ih]
  | swap a b l =>
      simp only [parity]
      cases a <;> cases b <;> cases parity l <;> decide
  | trans _ _ a b => exact a.trans b

theorem shrink (a b c : Bool) (rest : List Bool) :
    parity (a :: b :: c :: rest) = parity ((decode (a,b,c)).1 :: rest) := by
  simp only [decode,parity]
  cases a <;> cases b <;> cases c <;> cases parity rest <;> decide

theorem expand (x a b : Bool) (rest : List Bool) :
    let v := encode x a b
    parity (v.1 :: v.2.1 :: v.2.2 :: rest) = parity (x :: rest) := by
  dsimp [encode]
  rw [shrink]
  have h := inverse x a b
  unfold encode at h
  rw [h]

-- Two mixed tensor equations, section 05.
theorem no_mixed_entry (a b x y : Rat)
    (h1 : a*x-b*y=0) (h2 : b*x+a*y=0) (h3 : a*a+b*b ≠ 0) :
    x=0 ∧ y=0 := by
  have h4 : (a*a+b*b)*x = 0 := by
    calc
      _ = a*(a*x-b*y)+b*(b*x+a*y) := by grind
      _ = _ := by rw [h1,h2]; grind
  have h5 : (a*a+b*b)*y = 0 := by
    calc
      _ = a*(b*x+a*y)-b*(a*x-b*y) := by grind
      _ = _ := by rw [h1,h2]; grind
  grind

-- The two competing contact counts for arbitrary degree lists.
def degreeSum : List Rat → Rat
  | [] => 0
  | x::xs => x + degreeSum xs
def triples : List Rat → Rat
  | [] => 0
  | x::xs => x*(x-1)/2 + triples xs
def forks : List Rat → Rat
  | [] => 0
  | x::xs => (x-1)*(x-2)/2 + forks xs

theorem excess (ds : List Rat) :
    triples ds - forks ds = degreeSum ds - (ds.length : Rat) := by
  induction ds with
  | nil => simp [triples,forks,degreeSum]
  | cons x xs ih => simp only [triples,forks,degreeSum,List.length_cons]; grind

theorem tree (ds : List Rat) (h : degreeSum ds = 2*((ds.length : Rat)-1)) :
    (ds.length : Rat) - triples ds = 2 - forks ds := by
  have := excess ds
  grind

theorem reflected (k L down up : Rat)
    (h1 : (2*k-1)*down=L-k+1)
    (h2 : (2*k+1)*up=L-k) :
    (2*k+1)*up-(2*k-1)*down = -1 := by grind

theorem cost :
    (1 / ((1/(2-1)) + 1/(2*1) + 4/2 + 8/(6-2)) : Rat) = 2/11 := by grind

#print axioms inverse
#print axioms X_cubes
#print axioms Z_cubes
#print axioms anon
#print axioms shrink
#print axioms expand
#print axioms no_mixed_entry
#print axioms excess
#print axioms tree
#print axioms reflected
#print axioms cost
end Distinctions.C28.Strangers

namespace Distinctions.C28.Collective
variable {Slot Job Axis : Type} [DecidableEq Slot]

def moved (i j : Slot) (w : Slot → Axis) (k : Slot) : Axis :=
    if k=i then w j else if k=j then w i else w k

def onBlock (b : Slot → Job) (w : Slot → Axis) : Prop :=
    ∀ i j, b i = b j → w i = w j

-- A nonuniform word acquires a different letter within one of its blocks.
-- A second site in each block is sufficient. No cardinality bound or
-- assumption that blocks have equal size is used.
theorem uniform_of_exchange (b : Slot → Job) (w : Slot → Axis)
    (room : ∀ i, ∃ k, k ≠ i ∧ b k = b i)
    (h : onBlock b w)
    (moves : ∀ i j, onBlock b (moved i j w)) :
    ∀ i j, w i = w j := by
  intro i j
  by_cases e : b i = b j
  · exact h i j e
  obtain ⟨k,ki,eq⟩ := room i
  have kj : k ≠ j := by
    intro e'
    exact e (eq.symm.trans (congrArg b e'))
  have a := moves i j k i eq
  simp [moved,ki,kj] at a
  exact (h k i eq).symm.trans a

theorem exchange_iff_uniform (b : Slot → Job) (w : Slot → Axis)
    (room : ∀ i, ∃ k, k ≠ i ∧ b k = b i) :
    (∀ i j, onBlock b (moved i j w)) ↔ (∀ i j, w i = w j) := by
  constructor
  · intro h
    apply uniform_of_exchange b w room _ h
    intro i j e
    have f := h i i i j e
    by_cases hji : j=i
    · rw [hji]
    · simpa [moved,hji] using f
  · intro h i j k l _
    unfold moved
    split <;> split <;> first | exact h _ _ | split <;> first | exact h _ _ | split <;> exact h _ _

#print axioms uniform_of_exchange
#print axioms exchange_iff_uniform
end Distinctions.C28.Collective
