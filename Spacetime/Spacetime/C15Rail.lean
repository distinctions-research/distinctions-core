module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/- Distinctions • Recursion C15. Finite algebra for two occupied rails.
   A supported pair of payload basis labels is arbitrary. -/
namespace Distinctions.Recursion.C15
variable {A B : Type}

def rail (x : Bool) (p : A × A) : A × A :=
  if x then p.swap else p

theorem two_contacts (a b : Bool) (p : A × A) :
    rail (xor a b) (rail b (rail a p)) = p := by
  cases a <;> cases b <;> cases p <;> rfl

/- Invertibility of a single blind station implies its discarded data
   discriminate two programs even on different unknown input words. -/
theorem residue_separates {E : Type} (station : (A × A) × B → (A × A) × E)
    (inj : Function.Injective station) (mark : Bool → B)
    (residue : Bool → (A × A) → E)
    (correct : ∀ a p, station (rail a p, mark a) = (p, residue a p))
    (indep : ∀ a p q, residue a p = residue a q)
    (x y : A) (hxy : x ≠ y) (p q : A × A) :
    residue false p ≠ residue true q := by
  intro he
  have eq : station (rail false (x,y), mark false) =
      station (rail true (x,y), mark true) := by
    rw [correct, correct, indep false (x,y) p, indep true (x,y) q, he]
  exact hxy (congrArg (fun t => t.1.1) (inj eq))

/- Matrix elements between |01> and |01> or |10>. -/
theorem crossed_entries {R : Type} [CommRing R] (s r : R)
    (diagonal : s * 0 = r * 1) (offdiagonal : s * 1 = r * 0) :
    s = 0 ∧ r = 0 := by
  simp at diagonal offdiagonal
  exact ⟨offdiagonal,diagonal.symm⟩

theorem parity_indicator {R : Type} [CommRing R] (a b c d u v : R) :
    (1 + u * (a*b)) * (1 + v * (c*d)) =
    1 + u*(a*b) + v*(c*d) + u*v*(a*b*c*d) := by ring

/- Exact deficit identity for square roots of two probability vectors.
   A finite alphabet is unrestricted. -/
theorem affinity_gap {R I : Type} [CommRing R] (t : Finset I) (a b : I → R)
    (ha : (∑ i ∈ t, (a i)^2) = 1) (hb : (∑ i ∈ t, (b i)^2) = 1) :
    (∑ i ∈ t, (a i - b i)^2) = 2 * (1 - ∑ i ∈ t, a i * b i) := by
  have h : ∀ i, (a i - b i)^2 = (a i)^2 + (b i)^2 - 2*(a i*b i) := by
    intro i
    ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ha, hb, ← Finset.mul_sum]
  ring

#print axioms two_contacts
#print axioms residue_separates
#print axioms crossed_entries
#print axioms parity_indicator
#print axioms affinity_gap
end Distinctions.Recursion.C15
