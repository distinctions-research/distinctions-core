module

public import Std

@[expose] public section

/- Arithmetic part of the three-gap synchrony argument, on an integer grid.
   P is a positive integer representing one period unit (pi after scaling).
   The open bands below are hypotheses on possible root locations. This file
   proves no Bessel identities, root bounds, irrationality statements, or
   passage to the continuum. The third root predicate is left abstract. -/

namespace Synchrony

def J1 (P x : Int) : Prop :=
  x = 0 ∨ ∃ n r : Int, 0 ≤ n ∧ 0 < 4*r ∧ 4*r < P ∧
    (x = n*P + r ∨ x = -(n*P + r))

def J2 (P x : Int) : Prop :=
  x = 0 ∨ ∃ n r : Int, 0 ≤ n ∧ 2*P < 4*r ∧ 4*r < 3*P ∧
    (x = n*P + r ∨ x = -(n*P + r))

theorem j1_neg {P x : Int} (hx : J1 P x) : J1 P (-x) := by
  rcases hx with h | ⟨n,r,hn,hr,hu,hs⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨n,r,hn,hr,hu,by omega⟩

/-- Allow the positive or negative branch with n = r = 0 for a zero root. -/
theorem j1_cases {P x : Int} (hP : 0 < P) (hx : J1 P x) :
    ∃ n r : Int, 0 ≤ n ∧ 0 ≤ 4*r ∧ 4*r < P ∧
    (x = n*P + r ∨ x = -(n*P + r)) := by
  rcases hx with h | ⟨n,r,hn,hr,hu,hs⟩
  · exact ⟨0,0,by decide,by decide,by omega,Or.inl (by simp [h])⟩
  · exact ⟨n,r,hn,by omega,hu,hs⟩

theorem no_inner_multiple {P : Int} (hP : 0 < P) (j : Int)
    (lo : 0 < j*P) (hi : j*P < P) : False := by
  by_cases h : 1 ≤ j
  · have hp := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ P by omega)
    rw [Int.one_mul] at hp
    omega
  · have hp := Int.mul_le_mul_of_nonneg_right (show j ≤ 0 by omega)
      (show 0 ≤ P by omega)
    rw [Int.zero_mul] at hp
    omega

/-- Exclude a sum in the strictly positive second band. In the first
    three sign cases the offset would be an integer multiple strictly
    inside (0,P). Two nonpositive summands cannot reach a positive sum. -/
theorem exclude_positive {P x y : Int} (hP : 0 < P)
    (hx : J1 P x) (hy : J1 P y) (k t : Int)
    (hk : 0 ≤ k) (ht : 2*P < 4*t) (hu : 4*t < 3*P)
    (he : x+y = k*P+t) : False := by
  obtain ⟨n,r,hn,hr,hr',hs⟩ := j1_cases hP hx
  obtain ⟨m,s,hm,hs0,hs',hty⟩ := j1_cases hP hy
  rcases hs with hx' | hx' <;> rcases hty with hy' | hy'
  · apply no_inner_multiple hP (n+m-k)
    all_goals rw [Int.sub_mul,Int.add_mul]; omega
  · apply no_inner_multiple hP (n-m-k)
    all_goals rw [Int.sub_mul,Int.sub_mul]; omega
  · apply no_inner_multiple hP (m-n-k)
    all_goals rw [Int.sub_mul,Int.sub_mul]; omega
  · have p : 0 ≤ P := by omega
    have h1 := Int.mul_nonneg hn p
    have h2 := Int.mul_nonneg hm p
    have h3 := Int.mul_nonneg hk p
    omega

theorem pair_vanishes {P x y : Int} (hP : 0 < P)
    (hx : J1 P x) (hy : J1 P y) (hs : J2 P (x+y)) : x+y = 0 := by
  rcases hs with hz | ⟨k,t,hk,ht,hu,h|h⟩
  · exact hz
  · exact (exclude_positive hP hx hy k t hk ht hu h).elim
  · exact (exclude_positive hP (j1_neg hx) (j1_neg hy) k t hk ht hu
      (by omega)).elim

theorem three_gaps {P A B C : Int} (hP : 0 < P)
    (J3 : Int → Prop) (common : ∀ x, J1 P x → J3 x → x = 0)
    (ha : J1 P A) (hb : J1 P B) (hc : J1 P C)
    (hab : J2 P (A+B)) (hbc : J2 P (B+C))
    (h3 : J3 (A+B+C)) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h1 := pair_vanishes hP ha hb hab
  have h2 := pair_vanishes hP hb hc hbc
  rw [h1,Int.zero_add] at h3
  have hc0 := common C hc h3
  omega

end Synchrony
