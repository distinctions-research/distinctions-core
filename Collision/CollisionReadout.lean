module

public import Std

@[expose] public section

/-!
# Reading a branch or a relative sign

For finitely many qubits, a string labels a computational basis vector.
The partial trace of |x⟩⟨y| over the exterior multiplies the restricted
outer product by the exterior inner product, a Kronecker delta. For
distinct x and y the vectors (|x⟩ ± |y⟩)/√2 are normalized. Doubling
their reduced density matrices leaves integer entries.

The proofs work directly with this entry formula for any index type.
They require no choice of an infinite tensor product.
-/

namespace Collision.Readout

universe u
variable {ι : Type u}

abbrev Basis (A : ι → Prop) := Subtype A → Bool
abbrev Kernel (A : ι → Prop) := Basis A → Basis A → Int

def restrict (A : ι → Prop) (x : ι → Bool) : Basis A := fun i => x i.val

def AgreeOutside (A : ι → Prop) (x y : ι → Bool) : Prop :=
  ∀ i, ¬ A i → x i = y i

open Classical in
/-- Entry (u,v) of the partial trace of |x⟩⟨y|. -/
noncomputable def traced (A : ι → Prop) (x y : ι → Bool) : Kernel A :=
  fun u v => if AgreeOutside A x y ∧ u = restrict A x ∧ v = restrict A y then 1 else 0

noncomputable def branch (A : ι → Prop) (x : ι → Bool) : Kernel A := traced A x x

inductive Sign where
  | plus
  | minus

/-- Twice the reduced density matrix when x ≠ y. -/
noncomputable def doubled (A : ι → Prop) (x y : ι → Bool) (s : Sign) : Kernel A :=
  let c : Int := match s with | .plus => 1 | .minus => -1
  fun u v => traced A x x u v + traced A y y u v +
    c * traced A x y u v + c * traced A y x u v

variable {A : ι → Prop} {x y : ι → Bool}

theorem AgreeOutside.symm (h : AgreeOutside A x y) : AgreeOutside A y x :=
  fun i hi => (h i hi).symm

theorem different_inside (orth : x ≠ y) (h : AgreeOutside A x y) :
    restrict A x ≠ restrict A y := by
  intro eq
  apply orth
  funext i
  by_cases hi : A i
  · exact congrFun eq ⟨i, hi⟩
  · exact h i hi

/-- For distinct u,v and M = 2ρ this is four times the probability
of projecting onto (|u⟩ + |v⟩)/√2. -/
def fourPlusProbability (u v : Basis A) (M : Kernel A) : Int :=
  M u u + M u v + M v u + M v v

/-- A single local two-outcome test distinguishes the signs perfectly. -/
theorem perfect_test (orth : x ≠ y) (h : AgreeOutside A x y) :
    fourPlusProbability (restrict A x) (restrict A y) (doubled A x y .plus) = 4 ∧
    fourPlusProbability (restrict A x) (restrict A y) (doubled A x y .minus) = 0 := by
  have ne := different_inside orth h
  have xx : AgreeOutside A x x := fun _ _ => rfl
  have yy : AgreeOutside A y y := fun _ _ => rfl
  simp [fourPlusProbability, doubled, traced, h, h.symm, ne, Ne.symm ne, xx, yy]

theorem signs_differ_iff (orth : x ≠ y) :
    doubled A x y .plus ≠ doubled A x y .minus ↔ AgreeOutside A x y := by
  constructor
  · intro diff
    apply Classical.byContradiction
    intro miss
    have rev : ¬ AgreeOutside A y x := fun e => miss e.symm
    apply diff
    funext u v
    simp [doubled, traced, miss, rev]
  · intro h eq
    obtain ⟨p, m⟩ := perfect_test orth h
    rw [eq, m] at p
    contradiction

theorem branches_differ_iff :
    branch A x ≠ branch A y ↔ ∃ i, A i ∧ x i ≠ y i := by
  have xx : AgreeOutside A x x := fun _ _ => rfl
  have yy : AgreeOutside A y y := fun _ _ => rfl
  constructor
  · intro diff
    apply Classical.byContradiction
    intro miss
    have eq : restrict A x = restrict A y := by
      funext i
      exact Classical.byContradiction fun ne => miss ⟨i.val, i.property, ne⟩
    apply diff
    funext u v
    classical
    simp [branch, traced, xx, yy, eq]
  · rintro ⟨i, hi, mark⟩ eq
    have ne : restrict A x ≠ restrict A y := fun e => mark (congrFun e ⟨i, hi⟩)
    have d := congrFun (congrFun eq (restrict A x)) (restrict A x)
    simp [branch, traced, xx, yy, ne] at d

/-- A single exterior bit that still records the branch hides the sign
from all of A, while the singleton itself can read the branch. -/
theorem untouched_record {i : ι} (outside : ¬ A i) (mark : x i ≠ y i) :
    doubled A x y .plus = doubled A x y .minus ∧
    branch (fun j => j = i) x ≠ branch (fun j => j = i) y := by
  have orth : x ≠ y := fun e => mark (congrFun e i)
  constructor
  · exact Classical.byContradiction fun ne => mark ((signs_differ_iff orth).mp ne i outside)
  · exact branches_differ_iff.mpr ⟨i, rfl, mark⟩

end Collision.Readout
