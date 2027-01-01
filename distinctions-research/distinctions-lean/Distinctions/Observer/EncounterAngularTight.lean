module

public import Distinctions.Observer.EncounterAngularBound
public import Distinctions.Observer.EncounterAngularMarginals

@[expose] public section

/-!
# The sharp number of modes in the two-triplet test

The transfer of two failed spin components is the product of the
single-arm moves. Its nine amplitudes fill the vector-vector corner
of the four-mode output. The scalar row and column are unused in
this part of the experiment.
-/

noncomputable section
namespace Distinctions.Observer.EncounterAngular
open Matrix

def index (i : Fin 4) : Ix := Fin.cases none (fun j => some j) i

def put (x : Box) (i j : Ix) : ℂ := match i,j with
  | some a,some b => x a b
  | _,_ => 0

def embed : Box →ₗ[ℂ] Pair 4 where
  toFun x := Matrix.of fun i j => put x (index i) (index j)
  map_add' x y := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply,Matrix.add_apply]
    cases index i <;> cases index j <;> simp [put]
  map_smul' c x := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply,Matrix.smul_apply]
    cases index i <;> cases index j <;> simp [put]

theorem embed_entry (x : Box) (i j : Axis) : embed x i.succ j.succ = x i j := rfl

theorem routed (a b : Axis) (i j : Fin 4) :
    embed (unit a b) i j =
      entry (move (basis (some a) none)) none (index i) *
      entry (move (basis (some b) none)) none (index j) := by
  change put (unit a b) (index i) (index j) =
    entry (returned (some a)) none (index i) * entry (returned (some b)) none (index j)
  rw [returned_some,returned_some]
  cases index i <;> cases index j <;> simp [put,entry,basisVec,unit,ite_and]
  split_ifs <;> rfl

def liftAxis (p : Axis → Axis) (i : Fin 4) : Fin 4 := Fin.cases 0 (fun j => (p j).succ) i
def liftSign (s : Axis → ℂ) (i : Fin 4) : ℂ := Fin.cases 1 s i

def action4 (p : Axis → Axis) (s : Axis → ℂ) : Pair 4 :=
  Matrix.of fun i j => if liftAxis p i = j then liftSign s i else 0

theorem fixes_head (p : Axis → Axis) (s : Axis → ℂ) :
    headProj 4 * action4 p s = action4 p s * headProj 4 := by
  apply Matrix.ext
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [headProj,Matrix.mul_apply,Fin.sum_univ_succ,action4,liftAxis,liftSign]
  exact Ne.symm (Fin.succ_ne_zero _)

theorem transformed (p : Axis → Axis) (s : Axis → ℂ) (x : Pair 4) (i j : Fin 4) :
    (action4 p s * x * (action4 p s)ᵀ) i j =
      liftSign s i * x (liftAxis p i) (liftAxis p j) * liftSign s j := by
  simp [Matrix.mul_apply,action4]

theorem matches_four (g : Box → Box) (p : Axis → Axis) (s : Axis → ℂ)
    (h : ∀ x i j, g x i j = s i * x (p i) (p j) * s j) : Matches (d := 4) embed g := by
  refine ⟨action4 p s,fixes_head p s,fun x => ?_⟩
  apply Matrix.ext
  intro i j
  rw [transformed]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [embed,put,index,liftAxis,liftSign,h]

theorem carries : Transfers embed := by
  constructor
  · intro x y h
    apply Matrix.ext
    intro i j
    exact congrArg (fun m : Pair 4 => m i.succ j.succ) h
  · intro r
    apply matches_four _ id (fun i => if r = i then 1 else -1)
    intro x i j
    by_cases h : r = i <;> by_cases g : r = j <;> simp [half,oddAxis,h,g]
  · intro a b
    apply matches_four _ (Equiv.swap a b) (fun _ => -1)
    intro x i j
    simp [permute]

theorem least : IsLeast {d | ∃ W : Box →ₗ[ℂ] Pair d, Transfers W} 4 := by
  refine ⟨⟨embed,carries⟩,?_⟩
  rintro d ⟨W,h⟩
  exact minimum h

end Distinctions.Observer.EncounterAngular
