module

public import Distinctions.Observer.ServiceGatePacking
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# A reversible cut with no spare stock labels

X indexes all the legal old states of a finite system, possibly
in a single weight sector. At state x there are h x binary requests
whose values must still be distinguishable at a common cut. Every
assignment to those requests must be supported. The old state also
has to be recoverable. The receiver can access a legal state from X
and an extra register of dimension H, including any accessible side
information.

The existence tests here are for a single unrestricted encoding at
the cut. They do not supply a local implementation. A request that
has already been resolved, a restricted set of joint assignments or
an enlarged set of temporary states changes what is being counted.
-/

noncomputable section
namespace Distinctions.Observer.RenewalCut

open Module Finset

variable {X : Type} [Fintype X] {h : X → ℕ} {H : ℕ}

abbrev Input {X : Type} (h : X → ℕ) := Σ x : X, Fin (2 ^ h x)

def Fits (h : X → ℕ) (H : ℕ) : Prop :=
  ∑ x, 2 ^ h x ≤ Fintype.card X * H

def Labels (h : X → ℕ) (H : ℕ) : Prop :=
  Nonempty (Input h ↪ X × Fin H)

def Coherent (h : X → ℕ) (H : ℕ) : Prop :=
  Nonempty (EuclideanSpace ℂ (Input h) →ₗᵢ[ℂ] EuclideanSpace ℂ (X × Fin H))

theorem labels_iff (h : X → ℕ) (H : ℕ) : Labels h H ↔ Fits h H := by
  simp only [Labels,Fits,Function.Embedding.nonempty_iff_card_le,Input,Fintype.card_sigma,
    Fintype.card_prod,Fintype.card_fin]

/-- An arbitrary injection of the amplitude spaces already suffices
for the obstruction, without an inner product assumption. -/
theorem linear_bound
    (L : EuclideanSpace ℂ (Input h) →ₗ[ℂ] EuclideanSpace ℂ (X × Fin H))
    (hl : Function.Injective L) : Fits h H := by
  have ht := LinearMap.finrank_le_finrank_of_injective hl
  simpa only [Fits,finrank_euclideanSpace,Input,Fintype.card_sigma,
    Fintype.card_prod,Fintype.card_fin] using ht

theorem coherent_iff (h : X → ℕ) (H : ℕ) : Coherent h H ↔ Fits h H := by
  constructor
  · rintro ⟨L⟩
    exact linear_bound L.toLinearMap L.injective
  intro hfit
  have room : Fintype.card (Input h) ≤
      finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (X × Fin H))) := by
    simpa only [finrank_top,finrank_euclideanSpace,Input,Fintype.card_sigma,
      Fintype.card_prod,Fintype.card_fin] using hfit
  obtain ⟨J,_⟩ := ServiceGate.reserve (Input h) _ room
  exact ⟨J⟩

/-- If each stock state carries the same number of independent
requests the extra dimension must pay for every bit. -/
theorem uniform [Nonempty X] (k H : ℕ) :
    Fits (fun _ : X => k) H ↔ 2 ^ k ≤ H := by
  simp only [Fits,sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_left_iff (Fintype.card_pos (α := X))

theorem extra (a : Fits h H) :
    ∑ x, (2 ^ h x - 1 : ℕ) ≤ (H-1) * Fintype.card X := by
  have he (x : X) : (2 ^ h x - 1 : ℕ) + 1 = 2 ^ h x :=
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  unfold Fits at a
  have sum_eq := sum_congr (s₁ := univ) rfl (fun x _ => he x)
  rw [← sum_eq] at a
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,Nat.mul_one] at a
  rw [Nat.sub_mul,one_mul,mul_comm H]
  omega

/-- Each state above the threshold costs at least 2^k - 1 labels
beyond its own old label. -/
theorem tail (a : Fits h H) (k : ℕ) :
    (2^k-1) * (univ.filter (fun x => k ≤ h x)).card ≤ (H-1) * Fintype.card X := by
  let s := univ.filter fun x => k ≤ h x
  calc
    _ = ∑ _x ∈ s, (2^k - 1 : ℕ) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ s, (2^h x - 1 : ℕ) := by
      refine sum_le_sum fun x hx => Nat.sub_le_sub_right ?_ 1
      exact Nat.pow_le_pow_right (by decide) (mem_filter.mp hx).2
    _ ≤ ∑ x, (2^h x - 1 : ℕ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := extra a

theorem full_stock (h : X → ℕ) : Fits h 1 ↔ ∀ x, h x = 0 := by
  constructor
  · intro a x
    have ht := tail a 1
    by_contra hn
    have hp : 0 < (univ.filter fun i => 1 ≤ h i).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ x,by omega⟩⟩
    rw [show (2^1-1:ℕ) = 1 by decide, one_mul,Nat.sub_self,zero_mul] at ht
    exact Nat.not_le_of_lt hp ht
  · intro hz
    simp [Fits,hz]

end Distinctions.Observer.RenewalCut
