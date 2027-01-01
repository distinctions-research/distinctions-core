module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A half exchange can finish through an occupied loan

The states are amplitudes on four registers, pointwise in any outside
reference label. We choose the phase in which a half exchange fixes the
symmetric sector. The physical two-half gate differs by a global factor −i.
-/

noncomputable section
namespace Distinctions.Observer.ReturnRoom.Loan
open Complex

/-- Sender, recipient and the two occupied loans. -/
structure Wires (α : Type*) where
  a : α
  b : α
  c : α
  d : α

variable {α : Type*}

def swap (s : Wires α) : Wires α := ⟨s.b, s.a, s.c, s.d⟩

def divert (l : Bool) (s : Wires α) : Wires α :=
  if l then ⟨s.d, s.b, s.c, s.a⟩ else ⟨s.c, s.b, s.a, s.d⟩

def cross (b : Bool) (s : Wires α) : Wires α :=
  if b then ⟨s.a, s.b, s.d, s.c⟩ else s

def nativePort (r : Bool) (s : Wires α) : Wires α :=
  if r then ⟨s.a, s.d, s.c, s.b⟩ else ⟨s.a, s.c, s.b, s.d⟩

/-- Where the second half exchange acts after the routing is undone. -/
def second (l r b : Bool) (s : Wires α) :=
  divert l (cross b (nativePort r (cross b (divert l s))))

theorem route (l r b : Bool) (s : Wires α) :
    second l r b s = if b = (l ^^ r) then swap s else nativePort (!l) s := by
  cases l <;> cases r <;> cases b <;> rfl

def half (x y : ℂ) := (1 + I) / 2 * x + (1 - I) / 2 * y

theorem close (x y : ℂ) : half (half x y) (half y x) = y := by
  unfold half
  ring_nf
  simp only [I_sq]
  ring

theorem diagonal (x : ℂ) : half x x = x := by unfold half; ring

/-- Pull back amplitudes along the two exchange permutations. -/
def circuit (l r b : Bool) (f : Wires α → ℂ) (s : Wires α) : ℂ :=
  let t := second l r b s
  half (half (f s) (f (swap s))) (half (f t) (f (swap t)))

theorem restored (l r : Bool) (f : Wires α → ℂ) (s : Wires α) :
    circuit l r (l ^^ r) f s = f (swap s) := by
  simp only [circuit, route, if_true, show swap (swap s) = s from rfl, close]

/-- With the loans and sender in their base state at output, read the
coefficient reaching the recipient. The input amplitude has support on
the sender alone. A missed crossing transmits only half the amplitude. -/
theorem delivered {l r b : Bool} (bad : b ≠ (l ^^ r)) (z u : α)
    (f : Wires α → ℂ)
    (absent : f ⟨z, u, z, z⟩ = 0)
    (left : f ⟨z, z, u, z⟩ = 0) (right : f ⟨z, z, z, u⟩ = 0) :
    circuit l r b f ⟨z, u, z, z⟩ = f ⟨u, z, z, z⟩ / 2 := by
  simp only [circuit, route, if_neg bad]
  cases l <;> simp [nativePort, swap, absent, left, right, half] <;>
    ring_nf <;> simp only [I_sq] <;> ring

theorem forced [Nontrivial α] (l r b : Bool) :
    (∀ (f : Wires α → ℂ) (s : Wires α), circuit l r b f s = f (swap s)) ↔
      b = (l ^^ r) := by
  classical
  refine ⟨fun all => ?_, fun e => e.symm ▸ restored l r⟩
  by_contra bad
  obtain ⟨z, u, ne⟩ := exists_pair_ne α
  let f : Wires α → ℂ := fun s => if s.a = u then 1 else 0
  have h := delivered bad z u f (by simp [f, ne]) (by simp [f, ne]) (by simp [f, ne])
  rw [all] at h
  norm_num [swap, f] at h

/-- One term of the Bell input on sender and reference, indexed by the
reference bit. The recipient and loans start at zero in this test only. -/
def input (ref : Bool) (s : Wires Bool) : ℂ :=
  if s.a = ref ∧ s.b = false ∧ s.c = false ∧ s.d = false then 1 else 0

/-- Contract the reference and recipient against the Bell target. The
two factors of 1/√2, from preparation and testing, give the divisor two. -/
def projection (l r b a c d : Bool) :=
  (circuit l r b (input false) ⟨a, false, c, d⟩ +
   circuit l r b (input true) ⟨a, true, c, d⟩) / 2

theorem test (l r b a c d : Bool) :
    projection l r b a c d =
      if a || c || d then 0 else if b = (l ^^ r) then 1 else 3 / 4 := by
  by_cases h : b = (l ^^ r)
  · subst b
    simp only [projection, restored]
    cases a <;> cases c <;> cases d <;> norm_num [input, swap]
  · simp only [projection, circuit, route, if_neg h]
    cases a <;> cases c <;> cases d <;> cases l <;>
      simp [input, nativePort, swap, half] <;> ring_nf <;> simp only [I_sq] <;> ring

theorem bell_score (l r b : Bool) :
    normSq (projection l r b false false false) =
      if b = (l ^^ r) then 1 else 9 / 16 := by
  by_cases h : b = (l ^^ r) <;> norm_num [test, h]

end Distinctions.Observer.ReturnRoom.Loan


