module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# The span of a family of nearly matching Bell strings

View a pairing as a matrix of amplitudes on two strings. At each site use
the equality function and all but one of the matrix units as local coordinates.
A change of partners on a set of sites can use an arbitrary function there.
The product outside that set stays fixed. Counting the possible non-default
coordinates bounds the entire linear span, including superpositions.
-/

noncomputable section
namespace Distinctions.Observer.MatchingSpan

open Finset Module

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

def same (v : D × D) : ℝ := if v.1 = v.2 then 1 else 0

/-- The label (z,z) stands for equality on the whole diagonal. -/
def unitAt (z : D) (l v : D × D) : ℝ :=
  if l = (z,z) then same v else if l = v then 1 else 0

def coeff (z : D) (f : D × D → ℝ) (l : D × D) : ℝ :=
  if l = (z,z) then f l else f l - same l * f (z,z)

omit [Fintype D] in
theorem coeff_same (z : D) (l : D × D) (hl : l ≠ (z,z)) :
    coeff z same l = 0 := by
  simp [coeff, hl, same]

theorem interpolate (z : D) (f : D × D → ℝ) (v : D × D) :
    ∑ l, coeff z f l * unitAt z l v = f v := by
  have he (l : D × D) :
      coeff z f l * unitAt z l v =
        (if l = (z,z) then f (z,z) * same v else 0) +
        (if l = v then f v - same v * f (z,z) else 0) := by
    by_cases hl : l = (z,z)
    · subst l
      by_cases hv : (z,z) = v
      · subst v
        simp [unitAt, coeff, same]
      · simp [unitAt, coeff, hv]
    · by_cases hv : l = v
      · subst v
        simp [unitAt, coeff, hl]
      · simp [unitAt, coeff, hl, hv]
  simp_rw [he, sum_add_distrib]
  simp [mul_comm (f (z,z))]

def support {B : Type} [DecidableEq B] (o : B) (l : I → B) : Finset I :=
  univ.filter fun i => l i ≠ o

def labels (I : Type) [Fintype I] [DecidableEq I] {B : Type} [Fintype B] [DecidableEq B]
    (o : B) (r : ℕ) : Finset (I → B) :=
  univ.filter fun l => (support o l).card ≤ r

abbrev Amp (I D : Type) := (I → D) → (I → D) → ℝ

def tensor (σ : Equiv.Perm I) (f : I → D × D → ℝ) : Amp I D :=
  fun x y => ∏ i, f i (x i,y (σ i))

def word (z : D) (σ : Equiv.Perm I) (l : I → D × D) : Amp I D :=
  tensor σ (fun i => unitAt z (l i))

theorem tensor_mem (z : D) (σ : Equiv.Perm I) (f : I → D × D → ℝ)
    (S : Finset I) (hf : ∀ i ∉ S, f i = same) {r : ℕ} (hr : S.card ≤ r)
    (V : Submodule ℝ (Amp I D))
    (hv : ∀ l ∈ labels I (z,z) r, word z σ l ∈ V) : tensor σ f ∈ V := by
  have he : tensor σ f = ∑ l : I → D × D, (∏ i, coeff z (f i) (l i)) • word z σ l := by
    funext x y
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul, word, tensor, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i l => coeff z (f i) l * unitAt z l (x i, y (σ i)))]
    simp_rw [interpolate]
  rw [he]
  apply V.sum_mem
  intro l _
  by_cases h : support (z,z) l ⊆ S
  · exact V.smul_mem _ (hv l (mem_filter.mpr ⟨mem_univ _, (card_le_card h).trans hr⟩))
  obtain ⟨i,hi,hs⟩ := not_subset.mp h
  have hz : coeff z (f i) (l i) = 0 := by
    rw [hf i hs]
    exact coeff_same _ _ (mem_filter.mp hi).2
  rw [prod_eq_zero (mem_univ i) hz, zero_smul]
  exact V.zero_mem

/-- Guess the first word only at changed sites. On those sites use the
second coordinates in their original order relative to the center σ. -/
def guess (π σ : Equiv.Perm I) (b : I → D) (i : I) (v : D × D) : ℝ :=
  if π i = σ i then same v else
    if b i = v.1 ∧ b (π.symm (σ i)) = v.2 then 1 else 0

def keep (z : D) (π σ : Equiv.Perm I) (x : I → D) (i : I) : D :=
  if π i = σ i then z else x i

omit [Fintype I] [DecidableEq I] in
theorem changed (π σ : Equiv.Perm I) {i : I} (hi : π i ≠ σ i) :
    π (π.symm (σ i)) ≠ σ (π.symm (σ i)) := by
  rw [Equiv.apply_symm_apply]
  intro h
  exact hi ((congrArg π (σ.injective h)).trans (π.apply_symm_apply _))

omit [Fintype D] in
theorem guess_eq (z : D) (π σ : Equiv.Perm I) (x y b : I → D)
    (hb : ∀ i, π i = σ i → b i = z) :
    tensor σ (guess π σ b) x y =
      if b = keep z π σ x ∧ x = y ∘ π then 1 else 0 := by
  have e (i : I) : guess π σ b i (x i, y (σ i)) =
      if b i = keep z π σ x i ∧
        (if π i = σ i then x i = y (σ i) else b (π.symm (σ i)) = y (σ i))
      then (1 : ℝ) else 0 := by
    by_cases h : π i = σ i
    · simp [guess, keep, h, hb i h, same]
    · simp [guess, keep, h]
  have hiff :
      (∀ i ∈ (univ : Finset I), b i = keep z π σ x i ∧
        (if π i = σ i then x i = y (σ i) else b (π.symm (σ i)) = y (σ i))) ↔
      b = keep z π σ x ∧ x = y ∘ π := by
    constructor
    · intro h
      have hk : b = keep z π σ x := funext fun i => (h i (mem_univ i)).1
      refine ⟨hk, ?_⟩
      funext j
      obtain ⟨i,rfl⟩ := (σ.trans π.symm).surjective j
      have h' := (h i (mem_univ i)).2
      by_cases ha : π i = σ i
      · rw [if_pos ha] at h'
        simpa [Equiv.trans_apply, ← ha] using h'
      · rw [if_neg ha, hk, keep, if_neg (changed π σ ha)] at h'
        simpa [Equiv.trans_apply] using h'
    · rintro ⟨rfl,rfl⟩ i _
      refine ⟨rfl, ?_⟩
      split
      · rename_i ht
        simp [ht]
      · rename_i ht
        rw [keep, if_neg (changed π σ ht)]
        simp
  simp only [tensor, e, prod_boole, hiff]

def matching (π : Equiv.Perm I) (c : ℝ) : Amp I D :=
  fun x y => if x = y ∘ π then c else 0

theorem matching_mem (z : D) (π σ : Equiv.Perm I) {r : ℕ}
    (hr : (univ.filter fun i => π i ≠ σ i).card ≤ r)
    (V : Submodule ℝ (Amp I D)) (hv : ∀ l ∈ labels I (z,z) r, word z σ l ∈ V)
    (c : ℝ) : matching π c ∈ V := by
  classical
  let T := univ.filter fun b : I → D => ∀ i, π i = σ i → b i = z
  have ht (x : I → D) : keep z π σ x ∈ T :=
    mem_filter.mpr ⟨mem_univ _, fun i h => by simp [keep,h]⟩
  have he : matching π c = c • ∑ b ∈ T, tensor σ (guess π σ b) := by
    funext x y
    simp only [matching, Pi.smul_apply, smul_eq_mul, sum_apply]
    rw [sum_congr (s₂ := T) rfl (fun b hb => guess_eq z π σ x y b (mem_filter.mp hb).2)]
    by_cases h : x = y ∘ π <;> simp [h, ht]
  rw [he]
  apply V.smul_mem
  apply V.sum_mem
  intro b _
  apply tensor_mem z σ _ _ _ hr V hv
  intro i hi
  have hh : π i = σ i := by simpa using hi
  funext v
  simp [guess, hh]

/-- Dimension cost per center. The radius may exceed the string length. -/
def volume (n q r : ℕ) : ℕ :=
  ∑ k ∈ range (n+1), if k ≤ r then n.choose k * q^k else 0

section Count

variable {B : Type} [Fintype B] [DecidableEq B]

theorem fixed_support (o : B) (S : Finset I) :
    (univ.filter (fun l : I → B => support o l = S)).card = (Fintype.card B - 1)^S.card := by
  let f (i : I) (b : B) : ℕ := if (b ≠ o ↔ i ∈ S) then 1 else 0
  have hsum (i : I) : (∑ b, f i b) = if i ∈ S then Fintype.card B - 1 else 1 := by
    by_cases h : i ∈ S
    · have he : (univ.filter (fun b => b ≠ o)) = univ.erase o := by
        ext b
        simp
      simp only [f, h, iff_true, if_true, sum_boole, he, card_erase_of_mem, mem_univ,
        card_univ, Nat.cast_id]
    · simp [f,h]
  have hprod (l : I → B) : ∏ i, f i (l i) = if support o l = S then 1 else 0 := by
    simp only [f, prod_boole, mem_univ, forall_const]
    simp [support, Finset.ext_iff]
  have e := Fintype.prod_sum f
  simp_rw [hsum, hprod] at e
  simpa [prod_ite_mem, sum_boole] using e.symm

theorem card_labels (o : B) (r : ℕ) :
    (labels I o r).card = volume (Fintype.card I) (Fintype.card B - 1) r := by
  let f (l : I → B) : ℕ := if (support o l).card ≤ r then 1 else 0
  have h (S : Finset I) : (∑ l ∈ univ.filter (fun l : I → B => support o l = S), f l) =
      if S.card ≤ r then (Fintype.card B - 1)^S.card else 0 := by
    have he (l : I → B) (hl : l ∈ univ.filter fun l => support o l = S) :
        f l = if S.card ≤ r then 1 else 0 := by
      simp only [f, (mem_filter.mp hl).2]
    rw [sum_congr rfl he, sum_const, fixed_support]
    split <;> simp
  have e := sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset I).powerset)
    (g := support o) (fun l _ => mem_powerset.mpr (subset_univ _)) f
  simp_rw [h] at e
  rw [sum_powerset_apply_card (fun m => if m ≤ r then (Fintype.card B - 1)^m else 0)] at e
  simpa [volume, f, sum_boole, labels, mul_ite] using e.symm

end Count

/-- The centers can be chosen outside the family. Every matching in the cover
may have its own normalization, including a zero coefficient. -/
theorem span_bound (z : D) (F C : Finset (Equiv.Perm I)) (r : ℕ)
    (cover : ∀ π ∈ F, ∃ σ ∈ C, (univ.filter fun i => π i ≠ σ i).card ≤ r)
    (scale : Equiv.Perm I → ℝ) :
    finrank ℝ (Submodule.span ℝ ((fun π => matching (D := D) π (scale π)) '' (F : Set _))) ≤
      C.card * volume (Fintype.card I) (Fintype.card D ^ 2 - 1) r := by
  classical
  let T := C ×ˢ labels I (z,z) r
  let words := T.image (fun e => word z e.1 e.2)
  have inc : Submodule.span ℝ ((fun π => matching (D := D) π (scale π)) '' (F : Set _)) ≤
      Submodule.span ℝ (words : Set _) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨π,hπ,rfl⟩
    obtain ⟨σ,hσ,h⟩ := cover π hπ
    apply matching_mem z π σ h
    intro l hl
    apply Submodule.subset_span
    exact mem_image.mpr ⟨(σ,l), mem_product.mpr ⟨hσ,hl⟩,rfl⟩
  apply (Submodule.finrank_mono inc).trans
  apply (finrank_span_finset_le_card (R := ℝ) words).trans
  apply card_image_le.trans
  simp [T, card_labels, Fintype.card_prod, sq]

end Distinctions.Observer.MatchingSpan
