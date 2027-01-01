module

public import Distinctions.Observer.LearnerGate
public import Distinctions.Observer.PerfectVisit
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Coherent operation of the permutation learner

The physical evolution is a complex linear isometry onto the entire
collision space. The two clean columns have a common remainder on every
occupied address. For erasure, group the private and reference amplitudes
according to the parity that the writer has selected. That parity can
depend on the old history but never on the fresh bit.
-/

noncomputable section
namespace Distinctions.Observer.LearnerGate

open Scheduled Finset

local instance tapeBasis (n : ℕ) : Fintype (Tape n) := Fintype.ofFinite _

local instance wireEq (n : ℕ) : DecidableEq (Wires n) := Classical.typeDecidableEq _

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Wires n)

variable {ds : Program} {n : ℕ}

/-- The gate acts on amplitudes by permuting all computational coordinates. -/
def unitary (hs : Systematic ds) (n : ℕ) : Space n ≃ₗᵢ[ℂ] Space n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (gate hs n)

def ket (v : Wires n) : Space n := EuclideanSpace.single v 1

theorem on_basis (hs : Systematic ds) (v : Wires n) :
    unitary hs n (ket v) = ket (gate hs n v) :=
  EuclideanSpace.piLpCongrLeft_single (gate hs n) v (1:ℂ)

/-- Arbitrary coefficients, including correlations between the current
bit, the next bit and every allowed address. The returned bit factors
through the identity, since the remaining wires do not depend on x. -/
theorem clean_superposition {I : Type*} [Fintype I]
    (hs : Systematic ds) (hc : Clean ds) (a : I → Address n) (ha : ∀ i, room (a i))
    (c : I → Bool → Bool → ℂ) :
    unitary hs n (∑ i, ∑ x, ∑ w, c i x w • ket (w,send ds (a i) x)) =
      ∑ i, ∑ x, ∑ w, c i x w •
        ket (x, send ds (save (a i) (ha i) (a i).1 none) w) := by
  simp only [map_sum, map_smul, on_basis, clean hs hc _ (ha _)]

/-- The public naming is either the identity on the two copies or
the identity followed by a complement on the second copy. -/
def Parity (ds : Program) : Prop :=
  ∀ d ∈ ds, ∀ s, d.write s true = (true, !(d.write s false).2) ∧
    (d.write s false).1 = false

theorem policy_parity (N m : ℕ) : Parity (policy N m) := by
  intro d hd s
  simp only [policy,plan,suffix,List.mem_append,List.mem_replicate] at hd
  rcases hd with ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩ <;>
    subst d <;> cases s <;> exact ⟨rfl,rfl⟩

def flip (p : Word) : Word := (!p.1,!p.2)

theorem opposite (hp : Parity ds) (a : Address n) :
    (send ds a true).1 = flip (send ds a false).1 := by
  change (current ds a).write a.1 true = flip ((current ds a).write a.1 false)
  rcases current_cases ds a with h|h
  · rw [h]; rfl
  · obtain ⟨h₁,h₂⟩ := hp _ h a.1
    rw [h₁,flip,h₂]
    rfl

section Erasure

variable {I K : Type*} [Fintype I] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Slice the output of the writer on public word p. The vector z i
includes the preserved address, all past outputs and any reference.
Different histories are not required to be orthogonal. -/
def slice (ds : Program) (a : I → Address n) (z : I → K) (x : Bool) (p : Word) : K :=
  ∑ i, if (send ds (a i) x).1 = p then z i else 0

theorem erased (hs : Systematic ds) (hp : Parity ds) (a : I → Address n) (z : I → K) :
    PerfectVisit.Private (slice ds a z false) (slice ds a z true) := by
  have he (x : Bool) (p : Word) (h : p.1 ≠ x) : slice ds a z x p = 0 := by
    apply sum_eq_zero
    intro i _
    apply if_neg
    intro he
    exact h (he ▸ first hs (a i) x)
  have hf (p : Word) : slice ds a z true (flip p) = slice ds a z false p := by
    apply sum_congr rfl
    intro i _
    have hi : Function.Injective flip :=
      Function.LeftInverse.injective (g := flip) (by rintro ⟨i,j⟩; simp [flip])
    simp only [opposite hp, hi.eq_iff]
  constructor
  · intro v
    exact sum_bij' (fun i _ => flip i) (fun i _ => flip i)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (by rintro ⟨i,j⟩ _; simp [flip]) (by rintro ⟨i,j⟩ _; simp [flip])
      (fun i _ => by rw [hf])
  · intro v
    apply sum_eq_zero
    rintro ⟨i,j⟩ _
    cases i
    · rw [he true _ (by simp), smul_zero]
    · rw [he false _ (by simp), inner_zero_left, zero_smul]

end Erasure

end Distinctions.Observer.LearnerGate
