module

public import Distinctions.Physics.RecoilTrace
public import Distinctions.Physics.RecoilExact

@[expose] public section

/-! # Trace-distance saturation of the independent-reader inequality
The one-spin marginals are computed by repeated partial trace on the
whole register, both before and after the joint exponential evolution.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum Real
open scoped ComplexOrder Kronecker

def tailSplit (r : SpinRegister) : FactorSplit (Fin 2 × r.basis) where
  left := r.basis
  right := Fin 2
  index := Equiv.prodComm _ _

theorem tail_mean (r : SpinRegister) (ρ : Op (Fin 2 × r.basis)) (A : Op r.basis) :
    mean ((tailSplit r).marginal ρ) A = mean ρ ((1 : Qubit) ⊗ₖ A) := by
  let e := Equiv.prodComm r.basis (Fin 2)
  have he : ((1 : Qubit) ⊗ₖ A).submatrix e e = A ⊗ₖ (1 : Qubit) := by
    ext i j
    simp [e, mul_comm]
    exact Or.inl rfl
  rw [mean_relabel ρ ((1 : Qubit) ⊗ₖ A) e, he, ← local_mean]
  rfl

/-- Retain only the selected spin. -/
def spinMarginal (hbar d : ℝ) :
    (es : List ℝ) → Fin es.length → Op (readers hbar d es).basis → Qubit
  | [], j => Fin.elim0 j
  | _ :: es, j => Fin.cases partialTrace
      (fun l ρ => spinMarginal hbar d es l ((tailSplit (readers hbar d es)).marginal ρ)) j

theorem spinMarginal_density (hbar d : ℝ) (es : List ℝ) (j : Fin es.length)
    {ρ : Op (readers hbar d es).basis} (hr : Density ρ) :
    Density (spinMarginal hbar d es j ρ) := by
  induction es with
  | nil => exact Fin.elim0 j
  | cons ε es ih =>
    refine Fin.cases ?_ (fun l => ?_) j
    · exact Density.partialTrace (ι := Fin 2) (κ := (readers hbar d es).basis) hr
    · exact ih l ((tailSplit (readers hbar d es)).density_marginal hr)

theorem spinMarginal_mean (hbar d : ℝ) (es : List ℝ) (j : Fin es.length)
    (ρ : Op (readers hbar d es).basis) (A : Qubit) :
    mean (spinMarginal hbar d es j ρ) A = mean ρ (readerTest hbar d es j A) := by
  induction es with
  | nil => exact Fin.elim0 j
  | cons ε es ih =>
    let r := readers hbar d es
    refine Fin.cases ?_ (fun l => ?_) j
    · exact local_mean (κ := r.basis) ρ A
    · exact (ih l ((tailSplit r).marginal ρ)).trans (tail_mean r ρ _)

/-- Half of the trace norm of the difference of j's marginal states. -/
def spinDistance (hbar d : ℝ) (es : List ℝ) (j : Fin es.length) :=
  traceDistance (spinMarginal_density hbar d es j (readers_variance hbar d es).1)
    (spinMarginal_density hbar d es j (registerOutput_density hbar d es))

theorem spinDistance_eq {hbar d : ℝ} (hh : 0 < hbar) (hd : 0 < d) (es : List ℝ)
    (j : Fin es.length) (he : es.get j ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    spinDistance hbar d es j = 1 - 2 * es.get j := by
  have hm : IsLeast (readerErrors hbar d es j) ((1 - spinDistance hbar d es j) / 2) := by
    have h := helstrom (spinMarginal_density hbar d es j (readers_variance hbar d es).1)
      (spinMarginal_density hbar d es j (registerOutput_density hbar d es))
    simpa only [decisionError, spinMarginal_mean] using h
  linarith only [hm.unique (reader_optimal hh hd es j he)]


/-- Every finite list of target errors is realized with exact equality
in the trace-distance form at k = 1, for any independent particle. -/
theorem trace_saturation {κ : Type} [Fintype κ] [DecidableEq κ] {τ P : Op κ}
    (hτ : Density τ) (hp : P.IsHermitian) {hbar d : ℝ} (hh : 0 < hbar) (hd : 0 < d)
    (es : List ℝ) (he : ∀ e ∈ es, e ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let r := readers hbar d es
    (∀ j : Fin es.length, spinDistance hbar d es j = 1 - 2 * es.get j) ∧
    variance (τ ⊗ₖ r.state) (P ⊗ₖ (1 : Op r.basis) - (1 : Op κ) ⊗ₖ r.gen) - variance τ P =
      hbar ^ 2 / d ^ 2 * ∑ j, arcsin (spinDistance hbar d es j) ^ 2 := by
  have hs (j : Fin es.length) := spinDistance_eq hh hd es j (he _ (List.get_mem _ _))
  have hc := (independent_saturation hτ hp hh hd es he).2.2.2
  refine ⟨hs, hc.trans ?_⟩
  simp only [hs]
  congr 1
  let f (e : ℝ) := arcsin (1 - 2 * e) ^ 2
  calc
    _ = ((List.ofFn es.get).map f).sum := by rw [List.ofFn_get]
    _ = _ := by rw [List.map_ofFn, List.sum_ofFn]; rfl

end Distinctions.Physics
