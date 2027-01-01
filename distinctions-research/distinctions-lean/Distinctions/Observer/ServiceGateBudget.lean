module

public import Distinctions.Observer.MatchingCriterion
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Storage allowance for hidden Bell pairings

The width test counts real amplitudes. A basis for that real span also
covers all complex superpositions after embedding. The two finite bounds
below pay for a full bank of service ages and bound the reverse test's
rank fraction using the same spare places.
-/

noncomputable section
namespace Distinctions.Observer.ServiceGate.Budget

open Module Equiv Filter MatchingRate MatchingSpan Pairing

variable {I : Type} [Fintype I] [DecidableEq I]
variable (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]

abbrev Joint (I D : Type) := (I → D) → (I → D) → ℂ

def lift {D : Type} (v : Amp I D) : Joint I D := fun x y => (v x y : ℂ)

def source (F : Finset (Perm I)) : Submodule ℂ (Joint I D) :=
  Submodule.span ℂ ((fun π => lift (bell (D := D) π)) '' (F : Set (Perm I)))

omit [Nonempty D] in
theorem complex_width (F : Finset (Perm I)) :
    finrank ℂ (source D F) ≤ width D F := by
  classical
  let P := Submodule.span ℝ ((bell (D := D)) '' (F : Set (Perm I)))
  let B := finBasis ℝ P
  let v := fun i => lift (B i).val
  have hs : source D F ≤ Submodule.span ℂ (Set.range v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨π,hπ,rfl⟩
    let z : P := ⟨bell π,Submodule.subset_span ⟨π,hπ,rfl⟩⟩
    have he : lift (bell (D := D) π) = ∑ i, ((B.repr z i : ℝ) : ℂ) • v i := by
      have ht := congrArg (fun w : P => w.val) (B.sum_repr z)
      funext x y
      have hu := congrFun (congrFun ht x) y
      simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul] at hu
      change (z.val x y : ℂ) = _
      rw [← hu]
      simp [v,lift,Finset.sum_apply]
    change lift (bell (D := D) π) ∈ Submodule.span ℂ (Set.range v)
    rw [he]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  apply (Submodule.finrank_mono hs).trans
  apply (finrank_span_le_card (Set.range v)).trans
  rw [Set.toFinset_card]
  simpa only [Fintype.card_fin] using Fintype.card_range_le v

theorem of_entropy (hd : 2 ≤ Fintype.card D) {F : Family} (h : SmallEntropy D F)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (finrank ℂ (source D (F n)) : ℝ) ≤ Real.exp (ε*n) := by
  filter_upwards [(entropy_iff_span D hd F).mp h ε he] with n hn
  exact le_trans (by exact_mod_cast complex_width D (F n)) hn

/-- Each of n ages stores d² children for every supported parent. -/
theorem reserve {n b K d m L r : ℕ}
    (hm : 2*m ≤ n+L) (hc : n^2*b*d^2*K ≤ d^(2*m))
    (hr : r ≤ n*b*K*d^(n+L-2*m)) :
    n*d^2*r ≤ d^(n+L) := by
  calc
    _ ≤ n*d^2*(n*b*K*d^(n+L-2*m)) := Nat.mul_le_mul_left _ hr
    _ = n^2*b*d^2*K*d^(n+L-2*m) := by ring
    _ ≤ d^(2*m)*d^(n+L-2*m) := Nat.mul_le_mul_right _ hc
    _ = d^(n+L) := by rw [← pow_add,Nat.add_sub_of_le hm]

/-- Cross multiplication avoids a division by the subsystem dimension. -/
theorem reversed {n b K d m p : ℕ} (hm : m ≤ n) (hp : p ≤ b*K*d^(n-m)) :
    p*d^(2*m) ≤ b*K*d^(n+m) := by
  refine (Nat.mul_le_mul_right _ hp).trans ?_
  rw [mul_assoc, ← pow_add, show n-m+2*m = n+m by omega]

end Distinctions.Observer.ServiceGate.Budget
