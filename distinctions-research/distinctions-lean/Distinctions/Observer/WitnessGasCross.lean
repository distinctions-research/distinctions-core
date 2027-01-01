module

public import Distinctions.Observer.WitnessGasEcho
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Finite wave coordinates

Any row and any column, including crosses off the boundary, are a complete
set of coordinates. Store the intersection only once. Equality propagates
in both directions along a neighboring line by cancellation on one cell.
-/

namespace Distinctions.Observer.WitnessGas.Echo
namespace Cross

abbrev Grid := Nat → Nat → K
abbrev Data (m n : Nat) := (Fin (m+1) → K) × (Fin n → K)

def IsWave (m n : Nat) (f : Grid) : Prop :=
  ∀ i, i < m → ∀ j, j < n →
    f (i+1) (j+1) = square (f i j) (f (i+1) j) (f i (j+1))

variable {m n : Nat}

theorem spread {P : Nat → Prop} (edge : ∀ i, i < m → (P i ↔ P (i+1)))
    {k : Nat} (hk : k ≤ m) (h : P k) : ∀ i, i ≤ m → P i := by
  have all : ∀ i, i ≤ m → (P i ↔ P 0) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => exact (edge i hi).symm.trans (ih (by omega))
  exact fun i hi => (all i hi).mpr ((all k hk).mp h)

theorem cancelNW (a b c d : K) : square a b c = square d b c ↔ a = d := by
  constructor
  · intro h
    have e := congrArg (fun x => plus x (u (plus b c))) h
    simpa only [square, raw_payload] using e
  · rintro rfl; rfl

theorem cancelSE (a b c d : K) : square a b c = square a d c ↔ b = d := by
  have inv : ∀ x : K, u (u (u x)) = x := by decide
  have comm : ∀ x y : K, plus x y = plus y x := by decide
  constructor
  · intro eq
    have e := congrArg (fun x => plus (u (u (plus x a))) c) eq
    simp only [square, comm a (u (plus b c)), comm a (u (plus d c)),
      raw_payload, inv] at e
    exact e
  · rintro rfl; rfl

theorem unique {f g : Grid} (hf : IsWave m n f) (hg : IsWave m n g)
    {a b : Nat} (ha : a ≤ m) (hb : b ≤ n)
    (row : ∀ i, i ≤ m → f i b = g i b)
    (col : ∀ j, j ≤ n → f a j = g a j) :
    ∀ i, i ≤ m → ∀ j, j ≤ n → f i j = g i j := by
  have rows : ∀ j, j ≤ n → ∀ i, i ≤ m → f i j = g i j := by
    apply spread (P := fun j => ∀ i, i ≤ m → f i j = g i j) _ hb row
    intro j hj
    constructor
    · intro eq
      apply spread (P := fun i => f i (j+1) = g i (j+1)) _ ha (col _ hj)
      intro i hi
      dsimp only
      rw [hf i hi j hj, hg i hi j hj, eq i (by omega), eq (i+1) hi]
      have symm : ∀ p q r : K, square p q r = square p r q := by decide
      rw [symm _ _ (f i (j+1)), symm _ _ (g i (j+1)), cancelSE]
    · intro eq
      apply spread (P := fun i => f i j = g i j) _ ha (col _ (by omega))
      intro i hi
      have e := eq (i+1) hi
      rw [hf i hi j hj, hg i hi j hj, eq i (by omega)] at e
      constructor
      · intro h
        rw [h] at e
        exact (cancelSE ..).mp e
      · intro h
        rw [h] at e
        exact (cancelNW ..).mp e
  exact fun i hi j hj => rows j hj i hi

/-- Grow the full grid from the two boundary lines. Only values inside
the requested rectangle matter. -/
def grow (x : Data m n) : Grid
  | 0, 0 => x.1 0
  | 0, j+1 => if h : j < n then x.2 ⟨j,h⟩ else z
  | i+1, 0 => if h : i < m then x.1 ⟨i+1,by omega⟩ else z
  | i+1, j+1 => square (grow x i j) (grow x (i+1) j) (grow x i (j+1))
termination_by i j => i+j

theorem wave (x : Data m n) : IsWave m n (grow x) := by
  intro i _ j _
  rw [grow]

/-- Replace the duplicated entry of the chosen column by its last value. -/
def read (a : Fin (m+1)) (b : Fin (n+1)) (f : Grid) : Data m n :=
  (fun i => f i b, fun j => f a (if j.val = b.val then n else j.val))

theorem agree (a : Fin (m+1)) (b : Fin (n+1)) (f g : Grid)
    (h : read a b f = read a b g) :
    (∀ i, i ≤ m → f i b = g i b) ∧ (∀ j, j ≤ n → f a j = g a j) := by
  have first : ∀ i, i ≤ m → f i b = g i b := fun i hi =>
    congrFun (congrArg Prod.fst h) ⟨i, by omega⟩
  have other : ∀ j, j < n →
      f a (if j = b.val then n else j) = g a (if j = b.val then n else j) :=
    fun j hj => congrFun (congrArg Prod.snd h) ⟨j,hj⟩
  refine ⟨first, ?_⟩
  intro j hj
  by_cases e : j = b.val
  · subst j
    exact first a (by omega)
  by_cases k : j = n
  · subst j
    simpa using other b.val (by omega)
  simpa [e] using other j (by omega)

theorem coordinates (a : Fin (m+1)) (b : Fin (n+1)) :
    Function.Bijective (fun x : Data m n => read a b (grow x)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro x y eq
  obtain ⟨r,c⟩ := agree _ _ _ _ eq
  have e := unique (wave x) (wave y) (a := a) (b := b) (by omega) (by omega) r c
  apply Prod.ext
  · funext i
    obtain ⟨i,h⟩ := i
    cases i with
    | zero => simpa [grow] using e 0 (by omega) 0 (by omega)
    | succ i => simpa [grow, show i < m by omega] using e (i+1) (by omega) 0 (by omega)
  · funext j
    simpa [grow] using e 0 (by omega) (j.val+1) j.isLt

end Cross
end Distinctions.Observer.WitnessGas.Echo
