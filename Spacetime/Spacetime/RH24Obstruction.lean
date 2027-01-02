module

public import Std

@[expose] public section

/-! Integer coordinates for the six-port example in Obstruction.md §5.
For one Z eigenvalue z, C stores real and imaginary parts. Internal port
coordinates equal sqrt(2) times their physical amplitudes. The recurrence
acts by k sqrt(2) H, with the a1-b1 link changed from k to k+d.
The coordinates let us check identities using only Int arithmetic. -/
namespace ReturnHome24.Obstruction

abbrev C := Int × Int
def add (a b : C) : C := (a.1 + b.1, a.2 + b.2)
def times (k : Int) (a : C) : C := (k * a.1, k * a.2)
def rot (z : Int) (a : C) : C := (a.1 - z*a.2, a.2 + z*a.1)
structure State where
  s : C
  a₁ : C
  a₂ : C
  b₁ : C
  b₂ : C
  t : C
deriving DecidableEq

def step (k d z : Int) (v : State) : State :=
  ⟨ times k (add v.a₁ v.a₂),
    add (times (2*k) v.s)
        (add (times (k+d) (rot (-z) v.b₁)) (times k (rot z v.b₂))),
    add (times (2*k) v.s)
        (add (times k (rot z v.b₁)) (times k (rot (-z) v.b₂))),
    add (times (2*k) v.t)
        (add (times (k+d) (rot z v.a₁)) (times k (rot (-z) v.a₂))),
    add (times (2*k) v.t)
        (add (times k (rot (-z) v.a₁)) (times k (rot z v.a₂))),
    times k (add v.b₁ v.b₂) ⟩

def layer (s a b t : C) : State := ⟨s,a,a,b,b,t⟩

theorem closed (k z : Int) (s a b t : C) :
    step k 0 z (layer s a b t) =
    layer (times (2*k) a) (times (2*k) (add s b))
      (times (2*k) (add t a)) (times (2*k) b) := by
  simp only [step, layer, times, add, rot, State.mk.injEq, Prod.mk.injEq]
  grind

def start : State := layer (1,0) (0,0) (0,0) (0,0)
def walk (k z : Int) : Nat → State
  | 0 => start
  | n+1 => step k 0 z (walk k z n)

theorem spinIndependent (k : Int) (n : Nat) :
    ∃ s a b t, ∀ z, walk k z n = layer s a b t := by
  induction n with
  | zero => exact ⟨(1,0),(0,0),(0,0),(0,0),fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨s,a,b,t,h⟩ := ih
    refine ⟨times (2*k) a, times (2*k) (add s b),
      times (2*k) (add t a), times (2*k) b, ?_⟩
    intro z
    rw [walk, h z, closed]

theorem loop : rot 1 (rot 1 (1,0)) = (0,2) ∧
    rot (-1) (rot (-1) (1,0)) = (0,-2) := by decide

def second (k d z : Int) : State := step k d z (step k d z start)

theorem twoStep (k d z : Int) :
    second k d z =
      ⟨(4*k*k,0),(0,0),(0,0),(4*k*k + 2*k*d,2*k*d*z),(4*k*k,0),(0,0)⟩ := by
  simp only [second, step, start, layer, times, add, rot, State.mk.injEq, Prod.mk.injEq]
  grind

def innerIm (a b : C) : Int := a.1*b.2 - a.2*b.1
def witness (k d z : Int) : Int :=
  let b := (second k d z).b₁
  let c := (second k (-d) z).b₁
  innerIm (add b c) (add b (times (-1) c))

theorem signedWitness (k d z : Int) : witness k d z = 32*k*k*k*d*z := by
  simp only [witness, twoStep, innerIm, add, times]
  grind

theorem twoSigns : witness 2 1 1 = 256 ∧ witness 2 1 (-1) = -256 := by decide

#print axioms closed
#print axioms spinIndependent
#print axioms loop
#print axioms twoStep
#print axioms signedWitness
#print axioms twoSigns
end ReturnHome24.Obstruction
