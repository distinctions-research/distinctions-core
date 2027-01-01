module

public import Distinctions.Physics.RecoilDynamics

@[expose] public section

/-!
# Product clusters as finite matrix factorizations

In each mixture component, separate one cluster from its complement by
a reordering of basis indices. The factor matrices and reordering may
depend on the component and cluster. This derives the needed statistical
factorization and commutation properties.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

variable {ι κ : Type}

theorem trace_relabel [Fintype ι] [Fintype κ] (X : Op ι) (e : κ ≃ ι) :
    (X.submatrix e e).trace = X.trace :=
  e.sum_comp fun i => X i i

theorem mean_relabel [Fintype ι] [Fintype κ] (ρ A : Op ι) (e : κ ≃ ι) :
    mean ρ A = mean (ρ.submatrix e e) (A.submatrix e e) := by
  rw [mean, mean, submatrix_mul_equiv, trace_relabel]

theorem commute_of_relabel [Fintype ι] [Fintype κ] {X Y : Op ι} (e : κ ≃ ι)
    (h : Commute (X.submatrix e e) (Y.submatrix e e)) : Commute X Y := by
  have he := h.eq
  rw [submatrix_mul_equiv, submatrix_mul_equiv] at he
  exact (show X * Y = Y * X by
    simpa using congrArg (fun A : Op κ => A.submatrix e.symm e.symm) he)

theorem binary_of_relabel [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Op ι} (e : κ ≃ ι) (h : Binary (A.submatrix e e)) : Binary A := by
  constructor
  · apply (posSemidef_submatrix_equiv e).mp
    change ((1 : Op ι).submatrix e e + A.submatrix e e).PosSemidef
    rw [submatrix_one_equiv]
    exact h.plus
  · apply (posSemidef_submatrix_equiv e).mp
    change ((1 : Op ι).submatrix e e - A.submatrix e e).PosSemidef
    rw [submatrix_one_equiv]
    exact h.minus

theorem mean_tensor_factor [Fintype ι] [Fintype κ] {ρ H : Op ι} (hr : Density ρ)
    (hh : H.IsHermitian) (σ K : Op κ) :
    mean (ρ ⊗ₖ σ) (H ⊗ₖ K) = mean ρ H * mean σ K := by
  have hi : (ρ * H).trace.im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star (ρ * H).trace = (ρ * H).trace
    rw [← trace_conjTranspose, conjTranspose_mul, hh.eq, hr.psd.isHermitian.eq, trace_mul_comm]
  rw [mean, mean, mean, ← mul_kronecker_mul, trace_kronecker, Complex.mul_re, hi,
    zero_mul, sub_zero]

variable {C J : Type}

/-- The c-versus-rest split of one component. The selected generator and
the tests assigned to c are local to the left factor. Every other cluster
generator acts on the right. This even allows joint access within c. -/
structure ProductCut (ρ : Op ι) (G : C → Op ι) (A : J → Op ι) (g : J → C) (c : C) where
  left : Type
  right : Type
  [fl : Fintype left]
  [fr : Fintype right]
  [dl : DecidableEq left]
  [dr : DecidableEq right]
  index : (left × right) ≃ ι
  σ : Op left
  τ : Op right
  hσ : Density σ
  hτ : Density τ
  state : ρ.submatrix index index = σ ⊗ₖ τ
  H : Op left
  hH : H.IsHermitian
  generator : (G c).submatrix index index = H ⊗ₖ (1 : Op right)
  rest : ∀ l, l ≠ c → ∃ K : Op right, (G l).submatrix index index = (1 : Op left) ⊗ₖ K
  readout : ∀ j, g j = c → ∃ T : Op left, Binary T ∧
    (A j).submatrix index index = T ⊗ₖ (1 : Op right)

attribute [instance] ProductCut.fl ProductCut.fr ProductCut.dl ProductCut.dr

namespace ProductCut

variable {ρ : Op ι} {G : C → Op ι} {A : J → Op ι} {g : J → C} {c : C}
  (q : ProductCut ρ G A g c)

include q

theorem hermitian : (G c).IsHermitian := by
  apply (isHermitian_submatrix_equiv q.index).mp
  rw [q.generator, IsHermitian, adjoint_tensor, q.hH.eq, conjTranspose_one]

variable [Fintype ι]

theorem density : Density ρ := by
  have h : Density (ρ.submatrix q.index q.index) := by
    rw [q.state]
    exact density_tensor q.hσ q.hτ
  exact ⟨(posSemidef_submatrix_equiv q.index).mp h.psd,
    (trace_relabel ρ q.index).symm.trans h.normalized⟩

theorem generators {l : C} (hl : l ≠ c) : Commute (G c) (G l) := by
  obtain ⟨K, hk⟩ := q.rest l hl
  apply commute_of_relabel q.index
  rw [q.generator, hk]
  simp only [Commute, SemiconjBy, ← mul_kronecker_mul, one_mul, mul_one]

theorem local_test {l : C} {j : J} (hl : l ≠ c) (hj : g j = c) : Commute (G l) (A j) := by
  obtain ⟨K, hk⟩ := q.rest l hl
  obtain ⟨T, _, ht⟩ := q.readout j hj
  apply commute_of_relabel q.index
  rw [hk, ht]
  simp only [Commute, SemiconjBy, ← mul_kronecker_mul, one_mul, mul_one]

theorem test_binary [DecidableEq ι] {j : J} (hj : g j = c) : Binary (A j) := by
  obtain ⟨T, hb, ht⟩ := q.readout j hj
  apply binary_of_relabel q.index
  rw [ht]
  exact binary_left hb

theorem cross {l : C} (hl : l ≠ c) :
    mean ρ (G c * G l) = mean ρ (G c) * mean ρ (G l) := by
  obtain ⟨K, hk⟩ := q.rest l hl
  rw [mean_relabel ρ (G c * G l) q.index, mean_relabel ρ (G c) q.index,
    mean_relabel ρ (G l) q.index, ← submatrix_mul_equiv (G c) (G l) q.index q.index q.index, q.state, q.generator, hk,
    ← mul_kronecker_mul, mul_one, one_mul, mean_tensor_factor q.hσ q.hH,
    mean_tensor_factor q.hσ q.hH, mean_tensor_factor q.hσ isHermitian_one,
    q.hσ.mean_one, q.hτ.mean_one, mul_one, one_mul]

end ProductCut

/-- Theorem 8 on explicit finite cluster cuts with finite classical mixing.
C may contain unused labels. Its nonemptiness supplies a factorization
witness even for the empty reader list. The initial particle is independent
of the probes and the specified kick is P ⊗ I − I ⊗ B. -/
theorem product_cut_recoil {Ω : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype J]
    [Fintype C] [DecidableEq C] [Nonempty C] {τ P : Op κ}
    {w : Ω → ℝ} {σ : Ω → Op ι} {ρ : Op ι} {g : Ω → J → C}
    {G : Ω → C → Op ι} {A : J → Op ι} {B : Op ι}
    {ε : J → ℝ} {k : ℕ} {hbar d s : ℝ}
    (hτ : Density τ) (hp : P.IsHermitian)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hmix : ρ = ∑ i, w i • σ i)
    (cuts : ∀ i c, ProductCut (σ i) (G i) A (g i) c) (hsum : ∀ i, ∑ c, G i c = B)
    (hk : 0 < k) (hdepth : ∀ i c, (Finset.univ.filter fun j => g i j = c).card ≤ k)
    (hh : 0 < hbar) (hd : 0 < d) (he : ∀ j, ε j ≤ 1 / 2)
    (herr : ∀ j, decisionError (evolveState B s ρ) (evolveState B (s + d / hbar) ρ) (A j) ≤ ε j) :
    hbar ^ 2 / (k * d ^ 2) * ∑ j, Real.arcsin (1 - 2 * ε j) ^ 2 ≤
      variance (τ ⊗ₖ ρ) (P ⊗ₖ (1 : Op ι) - (1 : Op κ) ⊗ₖ B) - variance τ P := by
  obtain ⟨c⟩ := ‹Nonempty C›
  obtain ⟨i₀⟩ := ‹Nonempty Ω›
  have hσ : ∀ i, Density (σ i) := fun i => (cuts i c).density
  have hr : Density ρ := hmix.symm ▸ mixture_density hw hn hσ
  rw [independent_impulse hτ hr hp]
  exact cluster_recoil hw hn hσ hmix (fun i l => (cuts i l).hermitian) hsum
    (fun i l _ h => (cuts i l).generators h.symm) (fun i l _ h => (cuts i l).cross h.symm)
    (fun j => (cuts i₀ (g i₀ j)).test_binary rfl)
    (fun i j _ h => (cuts i (g i j)).local_test h rfl) hk hdepth hh hd he herr

end Distinctions.Physics
