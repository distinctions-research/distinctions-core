module

public import Distinctions.Observer.FormationMix
public import Distinctions.Observer.FormationCorners

@[expose] public section

/-!
# Effective tests for every point on the boundary

The two unassisted effects and the two joint projectors suffice.
Interpolate the transpose budget first, then the probability of
reporting. The construction uses a common four-spin space throughout.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange.ResourcePair

open Matrix SeparatedRead FormationCurve
open scoped ComplexOrder

theorem extremes (b : ℝ) (hb : 0 ≤ b) :
    Possible b 0 0 ∧ Possible b 1 (6/16) := by
  have h : Ready b 0 := by
    have h0 : pt (0 : Op) = 0 := rfl
    have hs := scale hb (PosSemidef.one (n := Index) (R := ℂ))
    simp only [Ready,h0,sub_zero,add_zero]
    exact ⟨PosSemidef.zero,PosSemidef.one,hs,hs.add PosSemidef.one⟩
  constructor
  · exact ⟨0,h,by simp [mass],by simp [singleMass]⟩
  · have h1 : Ready b 1 := by
      have hs := scale hb (PosSemidef.one (n := Index) (R := ℂ))
      simp only [Ready,turn_one,sub_self,add_zero]
      exact ⟨PosSemidef.one,PosSemidef.zero,hs.add PosSemidef.one,hs⟩
    exact ⟨1,h1,by norm_num [available.1],by norm_num [available.2]⟩

theorem base_corner : Possible 0 (12/16) (6/16) := by
  obtain ⟨hs,hd⟩ := Comparison.outcomes
  obtain ⟨_,_,he,hf⟩ := Comparison.distribution
  refine ⟨Comparison.different,?_,by linarith,by linarith⟩
  simp only [Ready,zero_smul,zero_add,Comparison.different,sub_sub_cancel,
    turn_sub,turn_one]
  exact ⟨hd.positive.1,hs.positive.1,by simpa only [Comparison.different,turn_sub,turn_one]
    using hd.positive.2,hs.positive.2⟩

theorem top_corners : Possible 1 (3/16) (3/16) ∧ Possible 1 (9/16) (6/16) := by
  obtain ⟨E,G,⟨a,b,c,d,e,f⟩,⟨g,h,i,j,k,l⟩⟩ := corners_three
  simp only [Possible,Ready,one_smul,← add_sub_assoc]
  exact ⟨⟨E,⟨a,b,c,d⟩,by linarith,by linarith⟩,⟨G,⟨g,h,i,j⟩,by linarith,by linarith⟩⟩

theorem lift_counts {k : ℕ} (hk : 1 ≤ k) (h3 : k ≤ 3) {y z : ℝ}
    (h : Attains k y z) : Possible (((k : ℝ)-1)/2) y z := by
  have h₀ : 0 ≤ ((k : ℝ)-1)/2 := by
    have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h₁ : ((k : ℝ)-1)/2 ≤ 1 := by
    have ht : (k:ℝ) ≤ 3 := by exact_mod_cast h3
    linarith
  obtain ⟨ha,ho⟩ := masses hk h3
  induction h with
  | never => exact (extremes _ h₀).1
  | always => exact (extremes _ h₀).2
  | inside =>
    rw [ha]
    convert blend (extremes 0 le_rfl).1 top_corners.1 h₀ h₁ using 1 <;> ring
  | enlarged =>
    rw [ha,ho]
    convert blend base_corner top_corners.2 h₀ h₁ using 1 <;> ring
  | mix h g ht hu ih ig =>
    convert blend ih ig ht hu using 1
    ring

theorem enlarge {b c y z : ℝ} (h : Possible b y z) (hbc : b ≤ c) :
    Possible c y z := by
  obtain ⟨E,⟨a,d,e,f⟩,i,j⟩ := h
  have hs := scale (sub_nonneg.mpr hbc) (PosSemidef.one (n := Index) (R := ℂ))
  refine ⟨E,⟨a,d,?_,?_⟩,i,j⟩
  · convert hs.add e using 1
    module
  · convert hs.add f using 1
    module

end Distinctions.Observer.FormationExchange.ResourcePair
