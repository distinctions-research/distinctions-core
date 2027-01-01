module

public import Distinctions.Observer.WitnessGasCross
public import Distinctions.Observer.WitnessGasCone

@[expose] public section

/-!
# The successful record fields give a disjoint lift

Only the comparison field is supplied. A lift is extracted from the
actual collision records. This makes the exceptional event independent
of a proposed initial assignment, even if chosen after seeing the marks.
-/
namespace Distinctions.Observer.WitnessGas.Echo.Line

open Cross
local infixl:65 " ⊞ " => plus

theorem same (a b : K) : a ⊞ b = z ↔ a = b := by
  rcases a with ⟨p,q⟩
  rcases b with ⟨r,t⟩
  cases p <;> cases q <;> cases r <;> cases t <;> decide

theorem cancelPair (a b c : K) : (a ⊞ b) ⊞ (a ⊞ c) = b ⊞ c := by
  have l (x y z : Bool) : ((x ^^ y) ^^ (x ^^ z)) = (y ^^ z) := by
    cases x <;> cases y <;> cases z <;> rfl
  exact Prod.ext (l _ _ _) (l _ _ _)

theorem medial (a b c d : K) :
    (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
  have l (x y z w : Bool) : ((x ^^ y) ^^ (z ^^ w)) = ((x ^^ z) ^^ (y ^^ w)) := by
    rw [Bool.xor_assoc, ← Bool.xor_assoc y, Bool.xor_comm y z, Bool.xor_assoc, Bool.xor_assoc]
  exact Prod.ext (l _ _ _ _) (l _ _ _ _)

theorem linear (a b c d e f : K) :
    square a b c ⊞ square d e f = square (a ⊞ d) (b ⊞ e) (c ⊞ f) := by
  have h (x y : K) : u x ⊞ u y = u (x ⊞ y) := by
    exact Prod.ext rfl (congrArg Prod.fst (medial (x.1,z.1) (x.2,z.1) (y.1,z.1) (y.2,z.1)))
  unfold square
  rw [medial, h, medial b c]

def diagonal (w : World) (x : Int) (t : Nat) : Grid :=
  fun i j => w (t+i+j) (x+i-j)
def difference (f g : Grid) : Grid := fun i j => f i j ⊞ g i j

def Lift (n : Nat) (D E F : Grid) : Prop :=
  IsWave n n E ∧ IsWave n n F ∧
  (∀ i ≤ n, ∀ j ≤ n, E i j = z ∨ F i j = z) ∧
  (∀ i < n, ∀ j < n, E i j ⊞ F (i+1) (j+1) = D i j)

def UniformSide (n : Nat) (D : Grid) : Prop :=
  ∀ E F, Lift n D E F →
    (∀ i ≤ n, ∀ j ≤ n, E i j = z) ∨ (∀ i ≤ n, ∀ j ≤ n, F i j = z)

def observed (d : World) (x : Int) : Grid :=
  difference (diagonal d x 2) (diagonal d x 4)

def Box (d : World) (v : History) (x : Int) (n : Nat) : Prop :=
  ∀ t ≤ 2*n+2, ∀ y, x-n ≤ y → y ≤ x+n → Pass d v t y

def answer (d : World) (b : Bool) : World := if b then fun t => d (t+2) else d

def Fits (d w : World) (n : Nat) (x : Int) (b : Bool) : Prop :=
  ∀ i < n, ∀ j < n, diagonal w x 2 i j = diagonal (answer d b) x 2 i j

theorem diamond {x : Int} {n t : Nat} {w : World}
    (h : ∀ i < n, ∀ j < n, WaveAt w (t+i+j) (x+i-j)) :
    IsWave n n (diagonal w x t) := by
  intro i hi j hj
  unfold diagonal
  rw [show t+(i+1)+(j+1) = t+i+j+2 by omega,
    show x+↑(i+1:Nat)-↑(j+1:Nat) = x+i-j by omega,
    show t+(i+1)+j = t+i+j+1 by omega,
    show x+↑(i+1:Nat)-j = x+i-j+1 by omega,
    show x+↑i-↑(j+1:Nat) = x+i-j-1 by omega]
  exact h i hi j hj

theorem subtract {f g : Grid} {n : Nat} (hf : IsWave n n f) (hg : IsWave n n g) :
    IsWave n n (difference f g) := by
  intro i hi j hj
  unfold difference
  rw [hf i hi j hj, hg i hi j hj, linear]

variable {d : World} {v : History} {n : Nat} {x : Int}

theorem issued_wave (run : Runs d v) (box : Box d v x n) (t : Nat) (ht : t ≤ 2) :
    IsWave n n (diagonal (issued d v) x t) := by
  apply diamond
  intro i hi j hj
  apply wave d v run <;> apply box <;> omega

theorem extract (run : Runs d v) (box : Box d v x n) (marks : ∀ t y, WaveAt d t y) :
    Lift n (observed d x)
      (difference (diagonal (issued d v) x 2) (diagonal d x 2))
      (difference (diagonal (issued d v) x 0) (diagonal d x 2)) := by
  have h : IsWave n n (diagonal d x 2) := diamond (fun _ _ _ _ => marks _ _)
  refine ⟨subtract (issued_wave run box 2 (by decide)) h,
    subtract (issued_wave run box 0 (by decide)) h, ?_, ?_⟩
  · intro i hi j hj
    unfold difference diagonal
    rw [same, same, show 2+i+j = i+j+2 by omega, Nat.zero_add]
    have p := (box (i+j+2) (by omega) (x+i-j) (by omega) (by omega)).2
    rcases p with h₁|h₁
    · right
      rw [run (i+j+1)] at h₁
      change (v (i+j+1) (x+i-j-1)).2.1 = _ at h₁
      rw [right d v run, Int.sub_add_cancel] at h₁
      exact h₁
    · exact .inl h₁
  · intro i hi j hj
    unfold observed difference diagonal
    rw [show 0+(i+1)+(j+1) = 2+i+j by omega, show 2+(i+1)+(j+1) = 4+i+j by omega,
      show x+↑(i+1:Nat)-↑(j+1:Nat) = x+i-j by omega, cancelPair]

theorem choice (run : Runs d v) (box : Box d v x n) (marks : ∀ t y, WaveAt d t y)
    (separated : UniformSide n (observed d x)) : ∃ b, Fits d (issued d v) n x b := by
  rcases separated _ _ (extract run box marks) with h|h
  · exact ⟨false, fun i hi j hj => (same ..).mp (h i (by omega) j (by omega))⟩
  · refine ⟨true, ?_⟩
    intro i hi j hj
    have e := (same ..).mp (h (i+1) hi (j+1) hj)
    unfold diagonal at e
    rw [show 0+(i+1)+(j+1) = 2+i+j by omega, show 2+(i+1)+(j+1) = 2+i+j+2 by omega,
      show x+↑(i+1:Nat)-↑(j+1:Nat) = x+i-j by omega] at e
    exact e

end Distinctions.Observer.WitnessGas.Echo.Line
