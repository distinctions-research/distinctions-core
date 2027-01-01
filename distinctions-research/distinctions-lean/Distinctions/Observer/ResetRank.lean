module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A blind subspace for ordered reset tests

For the local rays |0⟩ and |+⟩ on both sites, the two partial traces
and both cross-site contractions in one order give only fourteen
independent tests. The plus vector is left unnormalized because we test
for zero. Reversing the order on the *same* matrix supplies the missing
directions. The proof does not assume that two histories share a matrix.
-/

noncomputable section
namespace Distinctions.Observer.ResetRank

open Module LinearMap

abbrev Bit := Fin 2
abbrev Table := Bit → Bit → Bit → Bit → ℂ

/-- Rows and columns each carry two indices. The first two blocks trace
out one site. The last two pair a zero bra with a plus ket on the other site. -/
def tests : Table →ₗ[ℂ] Table where
  toFun M a b i j :=
    if a = 0 then
      if b = 0 then M 0 i 0 j + M 1 i 1 j else M i 0 j 0 + M i 1 j 1
    else
      if b = 0 then M 0 i j 0 + M 0 i j 1 else M i 0 0 j + M i 0 1 j
  map_add' M N := by
    funext a b i j
    simp only [Pi.add_apply]
    split <;> split <;> ring
  map_smul' z M := by
    funext a b i j
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split <;> split <;> ring

/-- Two complex coordinates describe precisely what goes undetected. -/
def hidden : (Bit → ℂ) →ₗ[ℂ] Table where
  toFun p a b i j :=
    if a = 1 ∧ b = 1 ∧ i = 0 ∧ j = 0 then p 0 else if i = j then p 1 else -p 1
  map_add' p q := by
    funext a b i j
    simp only [Pi.add_apply]
    split
    · rfl
    split <;> ring
  map_smul' z p := by
    funext a b i j
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split
    · rfl
    split <;> ring

theorem invisible (p : Bit → ℂ) : tests (hidden p) = 0 := by
  funext a b i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [tests, hidden]

def extract (M : Table) : Bit → ℂ := fun i => if i = 0 then M 1 1 0 0 else M 1 1 1 1

theorem recover (p : Bit → ℂ) : extract (hidden p) = p := by
  funext i
  fin_cases i <;> simp [extract, hidden]

/-- Every entry except (11,00) is linked to (11,11) by a path of zero sums. -/
theorem identify {M : Table} (h : tests M = 0) : M = hidden (extract M) := by
  have hz (a b i j : Bit) : tests M a b i j = 0 := by rw [h]; rfl
  funext a b i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j
  · linear_combination (norm := (simp [tests, hidden, extract]; ring)) hz 0 1 0 0 - hz 0 0 1 1
  · linear_combination (norm := (simp [tests, hidden, extract]; ring)) hz 1 0 0 0 - hz 0 1 0 0 + hz 0 0 1 1
  · linear_combination (norm := (simp [tests, hidden, extract]; ring)) hz 1 1 0 0 - hz 0 1 0 0 + hz 0 0 1 1
  · linear_combination (norm := (simp [tests, hidden, extract]; ring)) hz 1 1 0 1 - hz 1 0 0 0 + hz 0 1 0 0 - hz 0 0 1 1
  · linear_combination (norm := (simp [tests, hidden, extract]; ring)) hz 1 0 1 0 - hz 0 0 1 1
  · linear_combination (norm := (simp [tests, hidden, extract])) hz 0 0 1 1
  · linear_combination (norm := (simp [tests, hidden, extract]; ring)) hz 1 0 1 1 - hz 0 1 0 1 + hz 1 1 0 0 - hz 0 1 0 0 + hz 0 0 1 1
  · linear_combination (norm := (simp [tests, hidden, extract]; ring)) hz 0 1 0 1 - hz 1 1 0 0 + hz 0 1 0 0 - hz 0 0 1 1
  · linear_combination (norm := (simp [tests, hidden, extract]; ring)) hz 1 1 1 0 - hz 0 1 1 1
  · linear_combination (norm := (simp [tests, hidden, extract]; ring)) hz 1 1 1 1 - hz 0 0 0 1 + hz 1 0 0 0 - hz 0 1 0 0 + hz 0 0 1 1
  · linear_combination (norm := (simp [tests, hidden, extract])) hz 0 1 1 1
  · linear_combination (norm := (simp [tests, hidden, extract]; ring)) hz 0 0 0 1 - hz 1 0 0 0 + hz 0 1 0 0 - hz 0 0 1 1
  · rfl
  · linear_combination (norm := (simp [tests, hidden, extract]; ring)) hz 0 1 1 0 - hz 1 1 1 0 + hz 0 1 1 1
  · linear_combination (norm := (simp [tests, hidden, extract]; ring)) hz 0 0 1 0 - hz 1 0 1 0 + hz 0 0 1 1
  · rfl

theorem blind : ker tests = range hidden := by
  ext M
  constructor
  · intro h
    exact ⟨_, (identify h).symm⟩
  · rintro ⟨p,rfl⟩
    exact invisible p

theorem dimension : finrank ℂ Table = 16 := by
  norm_num [Table, Bit, finrank_pi_fintype]

theorem one_order : finrank ℂ (range tests) = 14 := by
  have hi : Function.Injective hidden := Function.LeftInverse.injective recover
  have h := tests.finrank_range_add_finrank_ker
  rw [blind, finrank_range_of_inj hi, finrank_pi, dimension] at h
  rw [show Fintype.card Bit = 2 from Fintype.card_fin 2] at h
  omega

def swap : Table →ₗ[ℂ] Table where
  toFun M i j k l := M k l i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem joint {M : Table} (h : tests M = 0) (h' : tests (swap M) = 0) : M = 0 := by
  obtain ⟨p, rfl⟩ := (show M ∈ range hidden by rw [← blind]; exact h)
  have he (i j : Bit) : tests (swap (hidden p)) 1 0 i j = 0 := by rw [h']; rfl
  have ha := he 0 0
  have hb := he 0 1
  simp [tests, swap, hidden] at ha hb
  have hp : p = 0 := by
    funext i
    fin_cases i
    · change p 0 = 0
      linear_combination hb - ha
    · change p 1 = 0
      exact ha
  rw [hp, map_zero]

theorem both_orders : finrank ℂ (range (tests.prod (tests.comp swap))) = 16 := by
  rw [finrank_range_of_inj, dimension]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro M h
  exact joint (congrArg Prod.fst h) (congrArg Prod.snd h)

end Distinctions.Observer.ResetRank
