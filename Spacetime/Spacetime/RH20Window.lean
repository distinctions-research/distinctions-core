module

public import Std

@[expose] public section

/-! ReturnHome XX. Finite pieces of the uniqueness and relocating-word proofs.
The analytical estimates, asymptotic combinatorics and Hamiltonian reduction
are stated and proved in Cost.md independently of this file. -/
namespace ReturnHome20.Window

/-- The two words ++−+−⋯− and ++−−−⋯−. False means minus. -/
def letter (live : Bool) (i : Nat) : Bool :=
  decide (i = 0 ∨ i = 1) || (live && decide (i = 3))

theorem noOverlap (l s : Nat) (a b : Bool) (hl : 5 ≤ l) (hs : 0 < s)
    (ht : s < l) :
    ¬ (∀ j : Nat, s + j < l → letter a (s + j) = letter b j) := by
  intro h
  have h0 := h 0 (by omega)
  by_cases he : s + 1 < l
  · have h1 := h 1 he
    cases a <;> cases b <;> simp [letter] at h0 h1 <;> omega
  · cases a <;> cases b <;> simp [letter] at h0 <;> omega

theorem ablation (i : Nat) : letter true i ≠ letter false i ↔ i = 3 := by
  by_cases hi : i = 3
  · subst i; decide
  · simp [letter, hi]

def sign (x : Bool) : Int := if x then 1 else -1

/-- Amplitudes in the joint X basis, scaled by two. -/
theorem twoSides (x y : Bool) :
    sign x + sign y = if x = y then 2 * sign x else 0 := by
  cases x <;> cases y <;> decide

theorem twoSidesSquare (x y : Bool) :
    (sign x + sign y)^2 = 2 * (1 + sign x * sign y) := by
  cases x <;> cases y <;> decide

/-- The old pair reaches the critical position of the new window. -/
theorem newPosition (i j : Nat) : (i + j) + 1 = (i + 1) + j := by omega

/-- Swap maps an arbitrary incoming register into the new site.
The displaced incumbent remains a recoverable factor. -/
def exchange {T : Type} (z : T × T) : T × T := (z.2, z.1)
theorem exchangeCargo {T : Type} (z : T × T) :
    (exchange z).2 = z.1 ∧ exchange (exchange z) = z := by
  exact ⟨rfl,rfl⟩

theorem fewFar (n k m : Nat) (mass : Nat → Nat) (limit : Nat)
    (h : ∀ i, i < k → mass i ≤ limit)
    (s : n = m + ((List.range k).map mass).sum) : n ≤ m + k * limit := by
  suffices aux : ((List.range k).map mass).sum ≤ k * limit by omega
  clear s
  induction k with
  | zero => simp
  | succ k ih =>
    have ak := h k (by omega)
    have step := ih (fun i hi => h i (by omega))
    rw [List.range_succ, List.map_append, List.sum_append, Nat.succ_mul]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

#print axioms noOverlap
#print axioms ablation
#print axioms twoSides
#print axioms twoSidesSquare
#print axioms newPosition
#print axioms exchangeCargo
#print axioms fewFar
end ReturnHome20.Window
