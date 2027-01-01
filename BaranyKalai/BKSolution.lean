module

public import BKDistinct
public import BKBridge

/-!
The proof imports XunDi Bai’s theorem for critical hypergraphs through
BKBridge. The upper bound transfers the labelled result to an arbitrary
target. The lower bound makes each witness a genuine set by giving its
nonzero points distinct radii while preserving their halfspace tests.
-/

public section
namespace Distinctions.TwoDeletions

/-- The least universal size equals the larger of the simplex and split
construction sizes. Here a is the ceiling of 2(d+2)/3. The theorem gives
both a sufficient bound and the impossibility of a smaller one. -/
theorem barany_kalai_two {d : ℕ} (hd : 1 ≤ d) :
    IsLeast (setCertificates d)
      (let a := (2 * (d + 2) + 2) / 3
       max (3 * (d + 1)) (a + (d + 2 - a) * Nat.choose a 2)) := by
  refine ⟨set_upper (certificate_exact_two hd bai_vmax_three).1, ?_⟩
  intro m hm
  have h := set_lower hd hm
  simpa only [bound, sizeAt, optimum, Nat.mul_comm (Nat.choose _ 2)] using h

end Distinctions.TwoDeletions
