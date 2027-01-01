module

public import Distinctions.Physics.Blocks

@[expose] public section

/-!
# Inventory estimation from word samples

Construct both conditional operators by summing their fibers. A report gives
a representative word with the same inventory as the realized word. Its
projected action is therefore determined, even if its order is arbitrary.
-/

noncomputable section
namespace Distinctions.FiniteGroupAvg
open Finset FiniteProbInfo

variable {Ω Γ E G A : Type} [Fintype Ω] [DecidableEq Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

/-- Zero on null fibers, the probability-weighted operator mean otherwise. -/
def estimator (P : Law Ω) (obs : Ω → Γ) (X : Ω → Module.End ℝ E) (j : Γ) :
    Module.End ℝ E :=
  let s := univ.filter (fun i => obs i = j)
  (∑ i ∈ s, P.mass i)⁻¹ • ∑ i ∈ s, P.mass i • X i

theorem estimator_conditional (P : Law Ω) (obs : Ω → Γ) (X : Ω → Module.End ℝ E) (v : E) :
    Conditional P obs (fun i => X i v) (fun j => estimator P obs X j v) := by
  intro j
  let s := univ.filter (fun i => obs i = j)
  simp only [smul_sub, sum_sub_distrib, ← Finset.sum_smul, estimator,
    LinearMap.smul_apply, LinearMap.sum_apply, smul_smul]
  by_cases h : ∑ i ∈ s, P.mass i = 0
  · have hz (i : Ω) (hi : i ∈ s) : P.mass i = 0 :=
      le_antisymm ((single_le_sum (f := P.mass) (fun a _ => P.nonneg a) hi).trans_eq h) (P.nonneg i)
    have hv : ∑ i ∈ s, P.mass i • X i v = 0 := sum_eq_zero fun i hi => by rw [hz i hi, zero_smul]
    unfold s at h hv
    rw [hv, smul_zero, sub_zero]
  · unfold s at h
    rw [← Finset.sum_mul, mul_inv_cancel₀ h, one_smul, sub_self]

/-- Multiplication order is the reverse of chronological block order. -/
def joined (word : Ω → List A) : List Ω → List A
  | [] => []
  | i :: l => joined word l ++ word i

omit [Fintype Ω] in
theorem product_joined (letter : A → G) (word : Ω → List A) (l : List Ω) :
    product letter (joined word l) = ordered (fun i => product letter (word i)) l := by
  induction l with
  | nil => simp [joined, product, ordered]
  | cons i l ih => rw [joined, product_append, ih, ordered_cons]

variable [Fintype (commutator G)]

/-- A generating alphabet fixes a common block length. Every full-support
block law at that length has a uniform geometric decay factor. The input law
for the whole experiment is specified by independent draws and a remainder.
The only reporting conditions concern words and labels. -/
theorem word_contraction (R : G →* Module.End ℝ E) (iso : ∀ g v, ‖R g v‖ = ‖v‖)
    (letter : A → G) (gen : Generates letter) (filler : A) :
    ∃ B : ℕ, 0 < B ∧
    ∀ {Ω Γ : Type} [Fintype Ω] [Nonempty Ω] [Fintype Γ] [DecidableEq Γ]
      (P : Law Ω) (obs : Ω → Γ) (word : Ω → List A),
      (∀ i, 0 < P.mass i) → (∀ i, (word i).length = B) →
      (∀ w : List A, w.length = B → ∃ i, word i = w) →
      (∀ i j, (word i).Perm (word j) → obs i = obs j) →
      ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧
      ∀ {Λ Δ C : Type} [Fintype Λ] [Fintype Δ] [Fintype C] [DecidableEq C]
        (t : ℕ) (Q : Law Λ) (D : Law Δ)
        (rem : Λ → Δ) (path : Λ → List Ω) (tail : Δ → List A)
        (coarse : Δ → List Γ → C) (label : Λ → C) (rep : C → List A) (v : E),
        (∀ f : Δ → List Ω → ℝ, Q.mean (fun i => f (rem i) (path i)) =
          D.mean (fun j => draw P (t/B) (f j))) →
        (∀ j, (tail j).length = t % B) →
        (∀ i, label i = coarse (rem i) ((path i).map obs)) →
        (∀ i, (tail (rem i) ++ joined word (path i)).Perm (rep (label i))) →
        let X i := R (product letter (tail (rem i) ++ joined word (path i)))
        Q.mean (fun i => ‖estimator Q label X (label i) v -
          R (product letter (rep (label i))) (average R (commutator G) v)‖^2) ≤
          α^(t/B) * ‖v - average R (commutator G) v‖^2 := by
  obtain ⟨B, hb, hB⟩ := common_length letter gen filler
  refine ⟨B, hb, ?_⟩
  intro Ω Γ _ _ _ _ P obs word pos _ full same
  let g i := product letter (word i)
  have H : Block R P obs g (estimator P obs (fun i => R (g i))) :=
    ⟨pos, iso, estimator_conditional P obs _, witness_of_full_support letter hB word full same⟩
  obtain ⟨α, ha, ha', bound⟩ := block_contraction H
  refine ⟨α, ha, ha', ?_⟩
  intro Λ Δ C _ _ _ _ t Q D rem path tail coarse label rep v iid _ report perm X
  refine bound t B hb Q D rem path (fun j => product letter (tail j)) coarse label
    (fun c => product letter (rep c)) (estimator Q label X) v iid report ?_ ?_
  · intro i
    have he := inventory R ((perm i).map letter) v
    change R (product letter (tail (rem i) ++ joined word (path i))) _ =
      R (product letter (rep (label i))) _ at he
    rw [product_append, product_joined] at he
    exact he
  · have he := estimator_conditional Q label X v
    simp only [X, product_append, product_joined] at he ⊢
    exact he

end Distinctions.FiniteGroupAvg
