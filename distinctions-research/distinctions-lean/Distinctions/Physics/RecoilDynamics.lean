module

public import Distinctions.Physics.SpeedLocal
public import Distinctions.Physics.RecoilProduct

@[expose] public section

/-! # Theorem 8 from finite-dimensional impulse dynamics

Theorems `cluster_recoil` and `reader_recoil` use no speed-limit or
trace-distance assumptions. Their inputs are matrix states, local
generator and measurement data, membership in clusters of bounded size,
and observed equal-prior error bounds. Factorization of cross moments is
the only statistical independence property used inside a component.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

variable {ι Ω C J : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype C]
  [DecidableEq C] [Fintype J]

/-- A finite convex mixture of matrix states is a state. -/
theorem mixture_density {w : Ω → ℝ} {σ : Ω → Op ι} (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hσ : ∀ i, Density (σ i)) :
    Density (∑ i, w i • σ i) := by
  constructor
  · have hpt (i : Ω) : (w i • σ i).PosSemidef := by
      have h := (hσ i).psd.conjTranspose_mul_mul_same (Real.sqrt (w i) • (1 : Op ι))
      rwa [conjTranspose_smul, conjTranspose_one, star_trivial, smul_mul_assoc, one_mul,
        mul_smul_comm, mul_one, smul_smul, Real.mul_self_sqrt (hw i)] at h
    classical
    suffices ∀ s : Finset Ω, (∑ i ∈ s, w i • σ i).PosSemidef from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, PosSemidef.zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hpt i).add ih
  · simp only [trace_sum, trace_smul, fun i => (hσ i).normalized, ← Finset.sum_smul, hn, one_smul]

/-- Cluster generators may change with the mixture component provided
their total B is fixed. The response of Aⱼ is determined by its cluster
since Aⱼ commutes with the remaining generators. -/
theorem cluster_recoil {w : Ω → ℝ} {σ : Ω → Op ι} {ρ : Op ι}
    {G : Ω → C → Op ι} {B : Op ι} {g : Ω → J → C} {A : J → Op ι}
    {ε : J → ℝ} {k : ℕ} {hbar d s : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hσ : ∀ i, Density (σ i))
    (hmix : ρ = ∑ i, w i • σ i)
    (hG : ∀ i c, (G i c).IsHermitian) (hsum : ∀ i, ∑ c, G i c = B)
    (hcomm : ∀ i c c', c ≠ c' → Commute (G i c) (G i c'))
    (hcross : ∀ i c c', c ≠ c' → mean (σ i) (G i c * G i c') =
      mean (σ i) (G i c) * mean (σ i) (G i c'))
    (ha : ∀ j, Binary (A j)) (hloc : ∀ i j c, c ≠ g i j → Commute (G i c) (A j))
    (hk : 0 < k) (hdepth : ∀ i c, (Finset.univ.filter fun j => g i j = c).card ≤ k)
    (hh : 0 < hbar) (hd : 0 < d) (he : ∀ j, ε j ≤ 1 / 2)
    (herr : ∀ j, decisionError (evolveState B s ρ) (evolveState B (s + d / hbar) ρ) (A j) ≤ ε j) :
    hbar ^ 2 / (k * d ^ 2) * ∑ j, Real.arcsin (1 - 2 * ε j) ^ 2 ≤ variance ρ B := by
  let R := fun j => response B (A j) s (s + d / hbar)
  let D := fun i j => |mean (σ i) (R j)|
  refine finite_recoil (R := R) (D := D) hw hn hσ hG hsum hcross hk hdepth hh hd he
    ?_ ?_ ?_ ?_ (by rw [hmix])
  · intro j
    rw [← hmix]
    unfold R
    rw [← error_formula]
    linarith only [herr j]
  · intro i j
    have hb : B.IsHermitian := by
      rw [← hsum i]
      exact hermitian_finset_sum _ (hG i)
    exact response_range (hσ i) hb (ha j) _ _
  · exact fun _ _ => le_abs_self _
  · intro i j
    have h := local_speed_limit (hσ i) (ha j) (hG i) (fun l => hcomm i l (g i j))
      (hloc i j) s (s + d / hbar)
    rw [hsum i, add_sub_cancel_left, abs_of_pos (div_pos hd hh), div_mul_eq_mul_div] at h
    exact h

/-- Group individual generators by cluster label. Empty labels contribute zero. -/
def grouped (g : J → C) (L : J → Op ι) (c : C) : Op ι :=
  ∑ j ∈ Finset.univ.filter (fun j => g j = c), L j

omit [DecidableEq ι] [Fintype C] in
theorem grouped_cross (g : J → C) (L : J → Op ι) (ρ : Op ι)
    (h : ∀ j j', g j ≠ g j' → mean ρ (L j * L j') = mean ρ (L j) * mean ρ (L j'))
    {c c' : C} (hne : c ≠ c') : mean ρ (grouped g L c * grouped g L c') =
      mean ρ (grouped g L c) * mean ρ (grouped g L c') := by
  have hsum (s : Finset J) (G : J → Op ι) : mean ρ (∑ j ∈ s, G j) = ∑ j ∈ s, mean ρ (G j) := by
    simp only [mean, Finset.mul_sum, trace_sum, Complex.re_sum]
  simp only [grouped, Finset.sum_mul, Finset.mul_sum, hsum]
  refine Finset.sum_congr rfl fun j' hj' => Finset.sum_congr rfl fun j hj => h j j' ?_
  rw [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hj').2]
  exact hne

/-- Theorem 8, finite impulse model. The two observations are calibrated
at s = x/ℏ and s + d/ℏ. The right side is the actual variance increase
for the stipulated momentum update P ⊗ I ↦ P ⊗ I − I ⊗ B. -/
theorem reader_recoil {κ : Type} [Fintype κ] [DecidableEq κ] {τ P : Op κ}
    {w : Ω → ℝ} {σ : Ω → Op ι} {ρ : Op ι} {g : Ω → J → C}
    {L A : J → Op ι} {B : Op ι} {ε : J → ℝ} {k : ℕ} {hbar d s : ℝ}
    (hτ : Density τ) (hp : P.IsHermitian)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hσ : ∀ i, Density (σ i))
    (hmix : ρ = ∑ i, w i • σ i)
    (hL : ∀ j, (L j).IsHermitian) (hsum : ∑ j, L j = B)
    (hcomm : ∀ j j', j ≠ j' → Commute (L j) (L j'))
    (hcross : ∀ i j j', g i j ≠ g i j' → mean (σ i) (L j * L j') =
      mean (σ i) (L j) * mean (σ i) (L j'))
    (ha : ∀ j, Binary (A j)) (hloc : ∀ l j, l ≠ j → Commute (L l) (A j))
    (hk : 0 < k) (hdepth : ∀ i c, (Finset.univ.filter fun j => g i j = c).card ≤ k)
    (hh : 0 < hbar) (hd : 0 < d) (he : ∀ j, ε j ≤ 1 / 2)
    (herr : ∀ j, decisionError (evolveState B s ρ) (evolveState B (s + d / hbar) ρ) (A j) ≤ ε j) :
    hbar ^ 2 / (k * d ^ 2) * ∑ j, Real.arcsin (1 - 2 * ε j) ^ 2 ≤
      variance (τ ⊗ₖ ρ) (P ⊗ₖ (1 : Op ι) - (1 : Op κ) ⊗ₖ B) - variance τ P := by
  have hr : Density ρ := hmix.symm ▸ mixture_density hw hn hσ
  rw [independent_impulse hτ hr hp]
  refine cluster_recoil (G := fun i => grouped (g i) L) hw hn hσ hmix
    (fun _ _ => hermitian_finset_sum _ hL) ?_ ?_
    (fun i _ _ hc => grouped_cross _ _ _ (hcross i) hc) ha ?_ hk hdepth hh hd he herr
  · exact fun i => (Finset.sum_fiberwise Finset.univ (g i) L).trans hsum
  · intro i c c' hne
    apply Commute.sum_left
    intro j hj
    apply Commute.sum_right
    intro l hl
    apply hcomm
    intro h
    apply hne
    exact (Finset.mem_filter.mp hj).2.symm.trans
      ((congrArg (g i) h).trans (Finset.mem_filter.mp hl).2)
  · intro i j c hc
    apply Commute.sum_left
    intro l hl
    exact hloc l j (fun h => hc ((Finset.mem_filter.mp hl).2.symm.trans (congrArg (g i) h)))

end Distinctions.Physics
