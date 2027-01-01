module

public import Distinctions.TwoDeletions.FanBound

@[expose] public section

/-!
# Reducing the remaining upper bound

Only a restricted class of critical hypergraphs at ranks at least four
needs a separate estimate. In that class every choice of two-element
transversals has graph witnesses bounded away from zero, in the precise
sense given by the fan estimate. At least one witness must also have a
strict rank deficit. No attainment assertion about hypergraphs is needed.
-/

namespace Distinctions.TwoDeletions
open Finset

theorem square_le_bound {d : ℕ} (hd : 2 ≤ d) : d^2 ≤ bound d := by
  apply le_max_of_le_right
  rw [← max_value d hd]
  have he : sizeAt d d = d^2 := by
    have hb : d.choose 2 * 2 = d * (d-1) := by
      simpa using Nat.choose_succ_right_eq d 1
    rw [sizeAt,show d+2-d=2 by omega,hb]
    nlinarith only [congrArg (d * ·) (show d-1+1 = d by omega)]
  rw [← he]
  exact le_sup (mem_Icc.mpr ⟨hd,by omega⟩)

theorem simplex_le_bound (d : ℕ) : (d+1)*3 ≤ bound d :=
  le_max_of_le_left (by rw [Nat.mul_comm])

namespace Pairs
variable {I V : Type} [Fintype I] [DecidableEq V] (P : Pairs I V)

/-- The only graph witness patterns left open by our elementary bounds. -/
def Intermediate (d : ℕ) :=
  (∃ i, (P.W i).card < d) ∧
  ∀ i, 2 ≤ (P.W i).card ∧ (8 ≤ d → 3 ≤ (P.W i).card) ∧
    4 * bound d < 4 * (d+2) + (P.W i).card * (d+2)^2

theorem intermediate_of_gt [DecidableEq I] {d : ℕ} (hd : 4 ≤ d)
    (hr : ∀ i, (P.A i).card ≤ d) (hlt : bound d < P.size) : P.Intermediate d := by
  have hsq := square_le_bound (d := d) (by omega)
  constructor
  · by_contra hc
    push Not at hc
    have hs := P.dense_case hr hc
    rcases (univ : Finset I).eq_empty_or_nonempty with he|⟨e,_⟩
    · simp [size,he] at hlt
    rw [P.U_size e] at hs
    have he := P.exterior_le (P.w_le hr) e
    have hw := P.w_le hr e
    nlinarith only [hsq,hs,he,hw,hd,hlt]
  · intro i
    have h := P.fan_estimate hr i
    have hgt : 4*bound d < 4*(d+2)+(P.W i).card*(d+2)^2 := by omega
    refine ⟨?_,?_,hgt⟩
    · by_contra hc
      have h1 : (P.W i).card ≤ 1 := by omega
      nlinarith only [hd,hsq,hgt,Nat.mul_le_mul_right ((d+2)^2) h1]
    · intro hd8
      by_contra hc
      have h2 : (P.W i).card ≤ 2 := by omega
      nlinarith only [hd8,hsq,hgt,Nat.mul_le_mul_right ((d+2)^2) h2]

end Pairs

/-- The restriction applies to every legal choice of pairs, so a single
choice outside this regime suffices to prove the upper bound. -/
def residualSizes (d : ℕ) : Set ℕ :=
  {n | ∃ (V : Type) (_ : DecidableEq V) (H : Finset (Finset V)), Critical H 3 ∧
    (∀ e ∈ H, e.card ≤ d) ∧ (H.biUnion id).card = n ∧
    (∀ P : Pairs ↥H V, (∀ i, P.A i = i.val) → P.Intermediate d)}

theorem residual_subset (d : ℕ) : residualSizes d ⊆ criticalSizes d 3 := by
  rintro n ⟨V,dec,H,hc,hr,he,_⟩
  exact ⟨V,dec,H,hc,hr,he⟩

theorem residual_of_gt {d n : ℕ} (hd : 4 ≤ d) (hn : n ∈ criticalSizes d 3)
    (hlt : bound d < n) : n ∈ residualSizes d := by
  obtain ⟨V,dec,H,hc,hr,rfl⟩ := hn
  refine ⟨V,dec,H,hc,hr,rfl,?_⟩
  intro P hP
  have he : P.size = (H.biUnion id).card := by
    apply congrArg Finset.card
    ext x
    constructor
    · intro h
      obtain ⟨i,_,hx⟩ := mem_biUnion.mp h
      rw [hP] at hx
      exact mem_biUnion.mpr ⟨i.val,i.property,hx⟩
    · intro h
      obtain ⟨e,he,hx⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨⟨e,he⟩,mem_univ _,by rw [hP]; exact hx⟩
  exact P.intermediate_of_gt hd (fun i => by rw [hP]; exact hr _ i.property) (he.symm ▸ hlt)

def ResidualUpper (d : ℕ) : Prop := ∀ n ∈ residualSizes d, n ≤ bound d

theorem residual_of_bai {d : ℕ} (hd : 4 ≤ d) (bai : VmaxThree d) : ResidualUpper d := by
  intro n hn
  apply le_max_of_le_right
  rw [← max_value d (by omega)]
  exact bai.2 (residual_subset d hn)

/-- Main upper bound with only the restricted upper estimate as input. -/
theorem restricted_upper {d n : ℕ} (hd : 1 ≤ d) (h : 4 ≤ d → ResidualUpper d)
    (hn : n ∈ coreSizes d 2) : n ≤ bound d := by
  by_cases hs : d ≤ 3
  · exact ((small_exact hd hs).2 hn).trans (simplex_le_bound d)
  rcases reduction hn with hc|hc
  · exact hc.trans (simplex_le_bound d)
  by_contra! hlt
  have hd4 : 4 ≤ d := by omega
  exact (not_le_of_gt hlt) (h hd4 n (residual_of_gt hd4 hc hlt))

end Distinctions.TwoDeletions
