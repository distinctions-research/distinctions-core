module

public import Distinctions.Observer.FirstPrograms
public import Distinctions.Observer.FirstAxes
public import Distinctions.Observer.FirstEffect

@[expose] public section

/-!
# A mixed program and a single answer measurement

At date N the same write and binary measurement serve every history.
To score a hit, rotate both the output and the measurement to coordinates
in which the current replacement writes zero. This is only a change of
basis. The first site is fixed across the entire experiment.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows
open Matrix FirstCorner FirstDecision FirstPacking FiniteMatrixQuantum Real
open scoped ComplexOrder

variable {I K L : Type} [Fintype I] [Fintype K] [DecidableEq K] [Fintype L]
    {N : ℕ} {ε : ℝ}

def errors (N i : ℕ) (A B : FirstSlice.Write I K) (E : Op (Word × K))
    (p : I → ℂ) (w : Word) : ℝ :=
  let F := readIn (axes N i) E
  if w.1 then loss (1-F) (axes N i * send B p) w.2
  else loss F (axes N i * send A p) w.2

structure Date (N : ℕ) (ε : ℝ) (A B : FirstSlice.Write I K)
    (E : Op (Word × K)) (q : ℕ → L → ℝ) (p : ℕ → L → I → ℂ) : Prop where
  privacy : Private A B
  positive : E.PosSemidef
  negative : (1-E).PosSemidef
  weights : ∀ i < N, ∀ l, 0 ≤ q i l
  probability : ∀ i < N, ∑ l, q i l = 1
  unit : ∀ i < N, ∀ l, 0 < q i l → star (p i l) ⬝ᵥ p i l = 1
  sound : ∀ i < N, ∀ w, ∑ l, q i l * errors N i A B E (p i l) w ≤ ε

variable {A B : FirstSlice.Write I K} {E : Op (Word × K)}
    {q : ℕ → L → ℝ} {p : ℕ → L → I → ℂ}

theorem Date.select (h : Date N ε A B E q p) :
    ∃ f : ℕ → I → ℂ, (∀ i < N, star (f i) ⬝ᵥ f i = 1) ∧
      ∀ i < N, ∀ w, errors N i A B E (f i) w ≤ 4*ε := by
  have get (i : ℕ) : ∃ x : I → ℂ, i < N →
      star x ⬝ᵥ x = 1 ∧ ∀ w, errors N i A B E x w ≤ 4*ε := by
    by_cases hi : i < N
    · obtain ⟨hp,hn⟩ := read_valid (axes_unit N i) h.positive h.negative
      have he (l : L) (w : Word) : 0 ≤ errors N i A B E (p i l) w := by
        unfold errors
        dsimp only
        split
        · exact Finset.sum_nonneg (fun _ _ => hn.re_dotProduct_nonneg _)
        · exact Finset.sum_nonneg (fun _ _ => hp.re_dotProduct_nonneg _)
      obtain ⟨l,hl,hc⟩ := pure_choice (q i) _ (h.weights i hi) (h.probability i hi)
        he (h.sound i hi)
      exact ⟨p i l,fun _ => ⟨h.unit i hi l hl,hc⟩⟩
    · exact ⟨0,fun lt => False.elim (hi lt)⟩
  choose f hf using get
  exact ⟨f,fun i hi => (hf i hi).1,fun i hi => (hf i hi).2⟩

end Distinctions.Observer.FirstRows
