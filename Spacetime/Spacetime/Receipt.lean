module

public import Std

@[expose] public section

/-! Microscopic injectivity and the two actions on an ordered frame. -/
namespace Receipt
variable {X : Type}
structure Frame (X : Type) where
  a : X
  b : X
  c : X
  d : X
  e : X
deriving DecidableEq

def R (q : Frame X) : Frame X := ⟨q.b,q.c,q.d,q.e,q.a⟩
def S (q : Frame X) : Frame X := ⟨q.b,q.c,q.a,q.e,q.d⟩
def rot : Nat → Frame X → Frame X
  | 0, q => q
  | n+1, q => rot n (R q)
theorem full_phase (q : Frame X) : S (rot 4 (S q)) = rot 6 q := by rfl
theorem full_lap (q : Frame X) : rot 5 q = q := by rfl

def home : Frame Nat := ⟨0,1,2,3,4⟩
def routes : Nat → Frame X → List (Frame X)
  | 0, q => [q]
  | n+1, q => routes n (R q) ++ routes n (S q)

theorem earliest : (routes 4 (S home)).contains (rot 5 home) = false ∧
    (routes 5 (S home)).count (rot 6 home) = 1 := by decide +kernel

def hit [DecidableEq X] (a b c : X) : X × X × X :=
  if a = b then (c,c,a) else if b = c then (b,a,a)
  else if a = c then (b,a,b) else (a,b,c)

def transfer [DecidableEq X] (a x y : X) :=
  let p := hit a a x
  let t := hit p.1 p.2.1 y
  let u := hit t.1 t.2.1 p.2.2
  (u.1,u.2.1,u.2.2,t.2.2)
theorem handoff [DecidableEq X] (a x y : X) :
    transfer a x y = (a,a,y,x) := by simp [transfer,hit]

def Inj (f : X → X) := ∀ ⦃u v⦄, f u = f v → u = v
def run (f : Bool → X → X) : List Bool → X → X
  | [], x => x
  | b::bs, x => run f bs (f b x)
theorem keep (f : Bool → X → X) (h : ∀ b, Inj (f b)) (w : List Bool) :
    Inj (run f w) := by
  induction w with
  | nil => intro x y e; exact e
  | cons b bs ih =>
    intro x y e
    exact h b (ih e)

theorem hidden {Y W : Type} (f : Bool → X → X) (h : ∀ b, Inj (f b))
    (w : List Bool) (a b : X) (test : X → Y) (res : X → W)
    (complete : ∀ x y, test x = test y → res x = res y → x = y)
    (different : test a ≠ test b) (restored : test (run f w a) = test (run f w b)) :
    res (run f w a) ≠ res (run f w b) := by
  intro e
  exact different (congrArg test (keep f h w (complete _ _ restored e)))
end Receipt
#print axioms Receipt.full_phase
#print axioms Receipt.earliest
#print axioms Receipt.handoff
#print axioms Receipt.hidden
