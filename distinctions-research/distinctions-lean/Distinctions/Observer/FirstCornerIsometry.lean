module

public import Distinctions.Observer.FirstCornerAlignment
public import Distinctions.Observer.FirstDecision

@[expose] public section

/-!
# The two orthogonal write isometries

An incoming density on at most two dimensions has an eigenvalue
at least one half. The same unit eigenvector supplies both singular
vectors of the cross matrix after applying the two logical writes.
-/

noncomputable section
namespace Distinctions.Observer.FirstCorner

open Matrix Finset FiniteMatrixQuantum

variable {L : Type} [Fintype L] [DecidableEq L]

theorem leading [Nonempty L] {G : Op L} (h : Density G) (hc : Fintype.card L ≤ 2) :
    ∃ (s : ℝ) (u : L → ℂ), 1/2 ≤ s ∧ star u ⬝ᵥ u = 1 ∧
      G *ᵥ u = (s : ℂ) • u := by
  have hh := h.psd.1
  have hs : ∑ i, hh.eigenvalues i = 1 := by
    have ht : G.trace = ∑ i, (hh.eigenvalues i : ℂ) := by
      conv_lhs => rw [hh.spectral_theorem,trace_mul_cycle,unitary.coe_star_mul_self,
        Matrix.one_mul,trace_diagonal]
      rfl
    rw [h.normalized] at ht
    simpa using (congrArg Complex.re ht.symm)
  have hm : ∃ i, 1/2 ≤ hh.eigenvalues i := by
    by_contra! he
    have ha := Finset.sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => he i)
    rw [hs,sum_const,card_univ,nsmul_eq_mul] at ha
    have hc' : (Fintype.card L : ℝ) ≤ 2 := by exact_mod_cast hc
    linarith
  obtain ⟨i,hi⟩ := hm
  refine ⟨_,⇑(hh.eigenvectorBasis i),hi,?_,?_⟩
  · have he := congrArg (fun M : Op L => M i i) (unitary.coe_star_mul_self hh.eigenvectorUnitary)
    simpa only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,IsHermitian.eigenvectorUnitary_apply,
      Matrix.one_apply_eq,dotProduct,Pi.star_apply] using he
  · simpa only [Complex.coe_smul] using hh.mulVec_eigenvectorBasis i

theorem length {V : Matrix Word L ℂ} {u : L → ℂ}
    (h : Vᴴ*V = 1) (hu : star u ⬝ᵥ u = 1) :
    weight (V *ᵥ u) = 1 := by
  have hv : star (V *ᵥ u) ⬝ᵥ (V *ᵥ u) = 1 := by
    rw [star_mulVec,dotProduct_mulVec,vecMul_vecMul,h,vecMul_one,hu]
  simpa [weight,FirstDecision.norm_sum] using congrArg Complex.re hv

theorem transport {U V : Matrix Word L ℂ} {G : Op L} {s : ℝ} {u : L → ℂ}
    (h : Vᴴ*V = 1) (hu : G *ᵥ u = (s : ℂ) • u) :
    (U*G*Vᴴ) *ᵥ (V *ᵥ u) = (s : ℂ) • (U *ᵥ u) := by
  rw [mulVec_mulVec,Matrix.mul_assoc _ Vᴴ,h,Matrix.mul_one,← mulVec_mulVec,hu,mulVec_smul]

theorem aligned [Nonempty L] {U V : Matrix Word L ℂ} {G : Op L} {d e : ℝ}
    (hu : Uᴴ*U = 1) (hv : Vᴴ*V = 1) (ho : Vᴴ*U = 0)
    (hg : Density G) (hc : Fintype.card L ≤ 2)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hd' : d^2 = 224*e)
    (ht : Probes (U*G*Vᴴ) (2*Real.sqrt e)) :
    ∃ (s : ℝ) (u : L → ℂ), 1/2 ≤ s ∧ star u ⬝ᵥ u = 1 ∧
      G *ᵥ u = (s : ℂ) • u ∧
      ∃ a b, Opposite a b ∧ Near d (U *ᵥ u) a ∧ Near d (V *ᵥ u) b := by
  obtain ⟨s,u,hs,hn,hv'⟩ := leading hg hc
  have hz : (U*G*Vᴴ)*(U*G*Vᴴ) = 0 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ,ho]
    simp
  have ha : (U*G*Vᴴ)ᴴ = V*G*Uᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hg.psd.1.eq,
      Matrix.mul_assoc]
  refine ⟨s,u,hs,hn,hv',align hz he hd hd' ht hs (length hu hn) (length hv hn)
    (transport hv hv') ?_⟩
  rw [ha]
  exact transport hu hv'

end Distinctions.Observer.FirstCorner
