module

public import Distinctions.Observer.ServiceGateBudget
public import Distinctions.Observer.ServiceGateRank
public import Distinctions.Observer.ServiceGatePacking
public import Distinctions.Observer.ServiceGateLeak

@[expose] public section

/-!
# One sharing gate and one decoder for a bank of service ages

The input identification is explicit so that it can respect the
physical arrival axis. The parent labels at different ages need not
have the same cardinality. We allocate the private output columns,
build the gate and estimate the effect of a possible reverse trigger.
The hypotheses about the occupied sectors and the tracial marginal
of the search path are separate from these dimension estimates.
-/

noncomputable section
namespace Distinctions.Observer.ServiceGate

open Module
open scoped InnerProductSpace

variable {I M : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
  {S O A D : Submodule ℂ (Wire I M)}
  {Θ : Wire I M ≃ₗᵢ⋆[ℂ] Wire I M} {F : Wire I M ≃ₗᵢ[ℂ] Wire I M}
  {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] {n b m L K d : ℕ}

abbrev Ages (sizes : Fin n → ℕ) := Σ j, Fin (sizes j)

theorem storage (sizes : Fin n → ℕ)
    (h : ∀ j, sizes j ≤ n*b*K*d^(n+L-2*m))
    (hm : 2*m ≤ n+L) (hc : n^2*b*d^2*K ≤ d^(2*m)) :
    Fintype.card (Ages sizes) * d^2 ≤ d^(n+L) := by
  have hs : Fintype.card (Ages sizes) ≤ n*(n*b*K*d^(n+L-2*m)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq (by simp)
  apply (Nat.mul_le_mul_right _ hs).trans
  rw [mul_right_comm]
  exact Budget.reserve hm hc le_rfl

theorem age_gate (sizes : Fin n → ℕ)
    (h : ∀ j, sizes j ≤ n*b*K*(Fintype.card I)^(n+L-2*m))
    (hm : 2*m ≤ n+L) (hc : n^2*b*(Fintype.card I)^2*K ≤ (Fintype.card I)^(2*m))
    (B : Submodule ℂ M) (space : (Fintype.card I)^(n+L) ≤ finrank ℂ B)
    (sector : ∀ z : Wire I M, (∀ i, z i ∈ B) → z ∈ A)
    (e : Input (Ages sizes) I ≃ₗᵢ[ℂ] S)
    (ht : Function.Involutive Θ) (hf : ∀ x, Θ (F (Θ (F x))) = x)
    (ho : ∀ x ∈ O, Θ (F x) ∈ O) (ha : A ≤ Oᗮ)
    (hr : ∀ x ∈ A, Θ x ∈ (O ⊔ A)ᗮ)
    (hd : D ≤ O) (hi : D ≤ S) (hp : S ≤ D ⊔ A)
    (hrev : ∀ y ∈ D, Θ (F y) ∈ Dᗮ)
    (P : Submodule ℂ H) (view : Wire I M →ₗᵢ[ℂ] Leak.Joint ι H)
    (test : ∀ y ∈ D, ∀ i, view y i ∈ P) :
    ∃ (J : EuclideanSpace ℂ (Ages sizes × I × I) →ₗᵢ[ℂ] M)
      (U : Wire I M ≃ₗᵢ[ℂ] Wire I M),
      (∀ w, J w ∈ B) ∧
      (∀ x i, U (e x) i = J (privateSlice (share x) i)) ∧
      (∀ x i, reader J (U (e x) i) = privateSlice (share x) i) ∧
      (∀ x, Θ (U (Θ x)) = U.symm x) ∧
      (∀ x ∈ untouched Θ F O D, U x = F x) ∧
      ∀ (R : ℕ → Wire I M ≃ₗᵢ[ℂ] Wire I M) (x : Wire I M) (t : ℕ),
        (∀ i < t, path F R x i ∈ O ∧ path F R x i ∈ Dᗮ) →
        (∀ i < t, Leak.Tracial (view (Θ (F (path F R x i))))) →
        ∀ v : Input (Ages sizes) I, ‖U (path U R x t) - route J (share v)‖ ≤
          2 * (t * Real.sqrt ((finrank ℂ P : ℝ) / finrank ℂ H)) +
            ‖path F R x t - e v‖ := by
  have room := (storage sizes h hm hc).trans space
  obtain ⟨J,hJ⟩ := reserve (Ages sizes × I × I) B
    (by simpa only [Fintype.card_prod,sq] using room)
  obtain ⟨U,hu,hb,hw,he⟩ := sharing_gate J e ht hf ho ha hr hd hi hp
    (route_sector sector J hJ) hrev
  refine ⟨J,U,hJ,hu,?_,hb,hw,?_⟩
  · intro x i
    rw [hu,decode]
  · intro R x t hn htr v
    apply (he R x t hn v).trans
    exact add_le_add (mul_le_mul_of_nonneg_left
      (Leak.cumulative P D view test (fun i => Θ (F (path F R x i))) t htr)
      (by norm_num)) le_rfl

end Distinctions.Observer.ServiceGate
