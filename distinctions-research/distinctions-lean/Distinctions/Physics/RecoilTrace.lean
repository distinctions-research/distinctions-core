module

public import Distinctions.Physics.SpeedHelstrom
public import Distinctions.Physics.RecoilCuts
public import Distinctions.Physics.RecoilPacking

@[expose] public section

/-!
# Finite recoil from distinguishability of reader marginals

Each reader has a fixed tensor split. Cluster splits may vary with the
mixture component. Only the generator supports and the component states
are specified. The local readouts are chosen by finite Helstrom duality.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum Real
open scoped ComplexOrder Kronecker

/-- A distinguished subsystem and its complement, up to a change of index. -/
structure FactorSplit (ι : Type) where
  left : Type
  right : Type
  [fl : Fintype left]
  [fr : Fintype right]
  [dl : DecidableEq left]
  [dr : DecidableEq right]
  index : (left × right) ≃ ι

attribute [instance] FactorSplit.fl FactorSplit.fr FactorSplit.dl FactorSplit.dr

namespace FactorSplit

variable {ι : Type} (q : FactorSplit ι)

/-- An observable implemented on the chosen subsystem. -/
def inside (H : Op ι) : Prop :=
  ∃ T : Op q.left, T.IsHermitian ∧ H.submatrix q.index q.index = T ⊗ₖ (1 : Op q.right)

/-- An operator implemented on its complement. -/
def outside (K : Op ι) : Prop :=
  ∃ L : Op q.right, K.submatrix q.index q.index = (1 : Op q.left) ⊗ₖ L

def independent (ρ : Op ι) : Prop :=
  ∃ (σ : Op q.left) (τ : Op q.right), Density σ ∧ Density τ ∧
    ρ.submatrix q.index q.index = σ ⊗ₖ τ

def marginal (ρ : Op ι) : Op q.left := partialTrace (ρ.submatrix q.index q.index)

variable {q} {H K ρ σ : Op ι}

theorem inside.hermitian (hh : q.inside H) : H.IsHermitian := by
  obtain ⟨T, ht, he⟩ := hh
  apply (isHermitian_submatrix_equiv q.index).mp
  rw [he, IsHermitian, adjoint_tensor, ht.eq, conjTranspose_one]

variable [Fintype ι]

theorem independent.density (h : q.independent ρ) : Density ρ := by
  obtain ⟨σ, τ, hs, ht, he⟩ := h
  have h' : Density (ρ.submatrix q.index q.index) := he.symm ▸ density_tensor hs ht
  exact ⟨(posSemidef_submatrix_equiv q.index).mp h'.psd,
    (trace_relabel ρ q.index).symm.trans h'.normalized⟩

theorem inside.commute (hh : q.inside H) (hk : q.outside K) : Commute H K := by
  obtain ⟨T, _, he⟩ := hh
  obtain ⟨L, hf⟩ := hk
  apply commute_of_relabel q.index
  rw [he, hf]
  simp only [Commute, SemiconjBy, ← mul_kronecker_mul, one_mul, mul_one]

theorem independent.cross (hr : q.independent ρ) (hh : q.inside H) (hk : q.outside K) :
    mean ρ (H * K) = mean ρ H * mean ρ K := by
  obtain ⟨σ, τ, hs, ht, he⟩ := hr
  obtain ⟨T, hT, he'⟩ := hh
  obtain ⟨L, hf⟩ := hk
  rw [mean_relabel ρ (H * K) q.index, mean_relabel ρ H q.index,
    mean_relabel ρ K q.index, ← submatrix_mul_equiv H K q.index q.index q.index, he, he', hf,
    ← mul_kronecker_mul, mul_one, one_mul, mean_tensor_factor hs hT,
    mean_tensor_factor hs hT, mean_tensor_factor hs isHermitian_one,
    hs.mean_one, ht.mean_one, mul_one, one_mul]

variable (q)

theorem density_marginal (hr : Density ρ) : Density (q.marginal ρ) := by
  have hu : Density (ρ.submatrix q.index q.index) :=
    ⟨hr.psd.submatrix _, (trace_relabel ρ q.index).trans hr.normalized⟩
  exact hu.partialTrace

/-- Distinguishability after discarding the complement. -/
def distance (hr : Density ρ) (hs : Density σ) :=
  traceDistance (q.density_marginal hr) (q.density_marginal hs)

variable [DecidableEq ι]

theorem local_optimum (hr : Density ρ) (hs : Density σ) :
    ∃ A : Op ι, q.inside A ∧ Binary A ∧ decisionError ρ σ A = (1 - q.distance hr hs) / 2 := by
  obtain ⟨T, hT, he⟩ := trace_test (q.density_marginal hr) (q.density_marginal hs)
  let A := (T ⊗ₖ (1 : Op q.right)).submatrix q.index.symm q.index.symm
  have ha : A.submatrix q.index q.index = T ⊗ₖ (1 : Op q.right) := by simp [A]
  refine ⟨A, ⟨T, hT.hermitian, ha⟩, binary_of_relabel q.index ?_, ?_⟩
  · rw [ha]
    exact binary_left (reflection_binary hT)
  · have hm (X : Op ι) : mean X A = mean (q.marginal X) T := by
      rw [mean_relabel X A q.index, ha, marginal, local_mean]
    rw [decisionError, hm, hm, distance, ← he]
    ring

end FactorSplit


variable {ι κ Ω C J : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
  [Fintype C] [DecidableEq C] [Nonempty C] [Fintype J]

/-- Finite mixture realizing a depth-k decomposition of the probe state.
The cluster versus rest tensor splits may depend on the mixture label i.
The reader splits, total generator, and marginal observations are common
to the entire mixture. Labels with no assigned readers are permitted. -/
structure ProbeSystem (ι Ω C J : Type) [Fintype ι] [Fintype Ω] [Fintype C] [DecidableEq C]
    [Fintype J] (k : ℕ) where
  reader : J → FactorSplit ι
  cluster : Ω → C → FactorSplit ι
  g : Ω → J → C
  G : Ω → C → Op ι
  B : Op ι
  state : Ω → Op ι
  w : Ω → ℝ
  weights : ∀ i, 0 ≤ w i
  normalized : ∑ i, w i = 1
  depth : ∀ i c, (Finset.univ.filter fun j => g i j = c).card ≤ k
  total : ∀ i, ∑ c, G i c = B
  product : ∀ i c, (cluster i c).independent (state i)
  support : ∀ i c, (cluster i c).inside (G i c)
  disjoint : ∀ i c l, c ≠ l → (cluster i c).outside (G i l)
  localize : ∀ i j c, c ≠ g i j → (reader j).outside (G i c)

namespace ProbeSystem
variable {k : ℕ} (p : ProbeSystem ι Ω C J k)

def initial := ∑ i, p.w i • p.state i

omit [DecidableEq ι] [Nonempty Ω] in
theorem density (i : Ω) : Density (p.state i) := by
  obtain ⟨c⟩ := ‹Nonempty C›
  exact (p.product i c).density

omit [Nonempty Ω] in
theorem initial_density : Density p.initial :=
  mixture_density p.weights p.normalized p.density

omit [DecidableEq ι] [Nonempty C] in
theorem hermitian : p.B.IsHermitian := by
  obtain ⟨i⟩ := ‹Nonempty Ω›
  rw [← p.total i]
  exact hermitian_finset_sum _ (fun c => (p.support i c).hermitian)

/-- Trace distance between the reduced states of reader j at settings s and t. -/
def distinguishability (s t : ℝ) (j : J) :=
  (p.reader j).distance (evolveState_density p.hermitian p.initial_density s)
    (evolveState_density p.hermitian p.initial_density t)

theorem range (s t : ℝ) (j : J) : p.distinguishability s t j ∈ Set.Icc (0 : ℝ) 1 :=
  trace_range ((p.reader j).density_marginal (evolveState_density p.hermitian p.initial_density s))
    ((p.reader j).density_marginal (evolveState_density p.hermitian p.initial_density t))

theorem optimal_tests (s t : ℝ) :
    ∃ A : J → Op ι, (∀ j, Binary (A j)) ∧
      (∀ i j c, c ≠ p.g i j → Commute (p.G i c) (A j)) ∧
      (∀ j, decisionError (evolveState p.B s p.initial) (evolveState p.B t p.initial) (A j)
        = (1 - p.distinguishability s t j) / 2) := by
  choose A hlocal hb he using fun j => (p.reader j).local_optimum
    (evolveState_density p.hermitian p.initial_density s)
    (evolveState_density p.hermitian p.initial_density t)
  exact ⟨A, hb, fun i j c h => ((hlocal j).commute (p.localize i j c h)).symm, he⟩

omit [DecidableEq ι] [Nonempty Ω] [Nonempty C] in
theorem commute (i : Ω) (c l : C) (h : c ≠ l) : Commute (p.G i c) (p.G i l) :=
  (p.support i c).commute (p.disjoint i c l h)

omit [DecidableEq ι] [Nonempty Ω] [Nonempty C] in
theorem cross (i : Ω) (c l : C) (h : c ≠ l) :
    mean (p.state i) (p.G i c * p.G i l) = mean (p.state i) (p.G i c) * mean (p.state i) (p.G i l) :=
  (p.product i c).cross (p.support i c) (p.disjoint i c l h)

variable [Fintype κ] [DecidableEq κ] {τ P : Op κ} {hbar d : ℝ}

/-- Finite Theorem 8 in terms of the exact marginal trace distances.
No candidate measurement, speed bound, or response estimate is required. -/
theorem trace_recoil (hτ : Density τ) (hp : P.IsHermitian) (hk : 0 < k)
    (hh : 0 < hbar) (hd : 0 < d) (s : ℝ) :
    hbar ^ 2 / (k * d ^ 2) * ∑ j, arcsin (p.distinguishability s (s + d / hbar) j) ^ 2 ≤
      variance (τ ⊗ₖ p.initial) (P ⊗ₖ (1 : Op ι) - (1 : Op κ) ⊗ₖ p.B) - variance τ P := by
  rw [independent_impulse hτ p.initial_density hp]
  let D := p.distinguishability s (s + d / hbar)
  obtain ⟨A, ha, hl, he⟩ := p.optimal_tests s (s + d / hbar)
  have hhalf (j : J) : (1 - D j) / 2 ≤ 1 / 2 := by
    have h0 : 0 ≤ D j := (p.range _ _ j).1
    linarith
  have h := cluster_recoil (ρ := p.initial) (ε := fun j => (1 - D j) / 2)
    p.weights p.normalized p.density rfl (fun i c => (p.support i c).hermitian)
    p.total p.commute p.cross ha hl hk p.depth hh hd hhalf (fun j => (he j).le)
  have ht (j : J) : 1 - 2 * ((1 - D j) / 2) = D j := by ring
  simp only [ht] at h
  exact h

/-- Integer refinement from the same tensor data. For perfect records
one can take q = 1 and n = ⌈R/k⌉. -/
theorem trace_packed_recoil (hτ : Density τ) (hp : P.IsHermitian)
    (hh : 0 < hbar) (hd : 0 < d) (s : ℝ) {n : ℕ} {q : ℝ}
    (hn : 0 < n) (hcard : (n - 1) * k < Fintype.card J) (hq : 0 ≤ q)
    (hbudget : ∑ j, (1 - p.distinguishability s (s + d / hbar) j) ≤ n * (1 - q)) :
    hbar ^ 2 / d ^ 2 * n * arcsin q ^ 2 ≤
      variance (τ ⊗ₖ p.initial) (P ⊗ₖ (1 : Op ι) - (1 : Op κ) ⊗ₖ p.B) - variance τ P := by
  rw [independent_impulse hτ p.initial_density hp]
  let D := p.distinguishability s (s + d / hbar)
  obtain ⟨A, ha, hl, he⟩ := p.optimal_tests s (s + d / hbar)
  refine packed_recoil (ε := fun j => (1 - D j) / 2) p.weights p.normalized p.density
    rfl (fun i c => (p.support i c).hermitian) p.total p.commute p.cross ha hl
    p.depth hh hd (fun j => (he j).le) hn hcard hq ?_
  rw [← Finset.sum_div, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact hbudget



/-- Perfect records. For positive R and k the integer quotient
(R − 1) / k + 1 equals the ceiling of R / k. -/
theorem perfect_recoil (hτ : Density τ) (hp : P.IsHermitian)
    (hh : 0 < hbar) (hd : 0 < d) (s : ℝ) (hcount : 0 < Fintype.card J)
    (hfull : ∀ j, p.distinguishability s (s + d / hbar) j = 1) :
    hbar ^ 2 / d ^ 2 * (↑((Fintype.card J - 1) / k + 1) : ℝ) * (π / 2) ^ 2 ≤
      variance (τ ⊗ₖ p.initial) (P ⊗ₖ (1 : Op ι) - (1 : Op κ) ⊗ₖ p.B) - variance τ P := by
  let n := (Fintype.card J - 1) / k + 1
  have hn : 0 < n := Nat.succ_pos _
  have hc : (n - 1) * k < Fintype.card J := by
    unfold n
    rw [Nat.add_sub_cancel]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  rw [← arcsin_one]
  exact p.trace_packed_recoil hτ hp hh hd s hn hc zero_le_one (by simp [hfull])

end ProbeSystem

end Distinctions.Physics
