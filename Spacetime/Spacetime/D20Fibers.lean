module

public import Spacetime.D20Rectangle

@[expose] public section

namespace Balance20

set_option maxHeartbeats 10000000
set_option maxRecDepth 5000

def count (w v : Marks) := Fintype.card {i : Code // run w (route i) = v}

def size (w : Marks) : ℕ :=
  if wt w = 0 ∨ wt w = 5 then 1
  else if wt w = 1 ∨ wt w = 4 then 5 else 10

theorem visible_exact : ∀ w : Marks, Fintype.card (Cell w) = size w := by
  decide +kernel

theorem fiber_exact : ∀ w v : Marks, wt w = wt v → count w v * size w = 60 := by
  decide +kernel

/-- Finite certificate of fixed Pauli words. The next lemma checks it. -/
def fixed : List ℕ := [
  1024, 64, 64, 64, 64, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 64, 4, 64, 4, 64, 4,
  64, 64, 4, 64, 4, 64, 4, 64, 4, 4,
  64, 64, 64, 64, 4, 64, 64, 4, 64, 64,
  64, 4, 64, 64, 64, 4, 64, 64, 4, 64,
  4, 64, 4, 64, 64, 64, 64, 64, 64, 64]

def ncert (i : Code) : ℕ := fixed.get i

/-- I, X, Y, Z coded by a pair of bits at each site. A permutation
    fixes the Pauli word iff it fixes each binary plane separately. -/
abbrev Plane (i : Code) := {p : Marks // run p (route i) = p}
def nfix (i : Code) := Fintype.card (Plane i × Plane i)

theorem pauli_cert (i : Code) : nfix i = ncert i := by
  have h : ∀ j : Code, Fintype.card (Plane j) * Fintype.card (Plane j) = ncert j := by
    decide +kernel
  unfold nfix
  rw [Fintype.card_prod,h]

def rank (w : Marks) : ℕ :=
  if wt w = 0 ∨ wt w = 5 then 56
  else if wt w = 1 ∨ wt w = 4 then 144 else 224

theorem sum_fixed (w : Marks) :
    (∑ i : Code, if run w (route i) = w then nfix i else 0) = count w w * rank w := by
  have h : ∀ v : Marks,
      (∑ i : Code, if run v (route i) = v then ncert i else 0) = count v v * rank v := by
    decide +kernel
  simp only [pauli_cert]
  exact h w

theorem all_bound {m : ℕ} (w : Pattern m) : (∏ i, rank (w i)) ≤ 224^m := by
  have h : ∀ v, rank v ≤ 224 := by
    intro v
    unfold rank
    split <;> first | decide | (split <;> decide)
  calc
    _ ≤ ∏ _i : Fin m, (224 : ℕ) := Finset.prod_le_prod (fun i _ => h (w i))
    _ = _ := by simp

end Balance20
#print axioms Balance20.visible_exact
#print axioms Balance20.fiber_exact
#print axioms Balance20.pauli_cert
#print axioms Balance20.sum_fixed
#print axioms Balance20.all_bound
