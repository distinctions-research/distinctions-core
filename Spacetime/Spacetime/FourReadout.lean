module

public import Spacetime.Triangles

/-! ReturnHome XVIII addendum, Four_Address_Readout.md.
Assume the two binary outputs have the stated common-time moments.
No derivation of the channel from the Hamiltonian is used. -/
@[expose] public section
noncomputable section
namespace Distinctions.FourReadout

/-- a and b are the two pair means, c the four-sign moment. -/
def law (a b c u v : ℝ) :=
  (1 + 3/64 * (u*a + v*b) + 35/8192 * u*v*c) / 4

def tv (p q : ℝ → ℝ → ℝ) :=
  (|p 1 1 - q 1 1| + |p 1 (-1) - q 1 (-1)| +
   |p (-1) 1 - q (-1) 1| + |p (-1) (-1) - q (-1) (-1)|) / 2

theorem nonnegative {a b c u v : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    0 ≤ law a b c u v := by
  have step {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) (by norm_num)).trans (by norm_num)
  unfold law
  linarith only [(abs_le.mp (step hu ha)).1, (abs_le.mp (step hv hb)).1,
    (abs_le.mp (step (step hu hv) hc)).1]

theorem normalized (a b c : ℝ) :
    law a b c 1 1 + law a b c 1 (-1) +
    law a b c (-1) 1 + law a b c (-1) (-1) = 1 := by
  unfold law
  ring

theorem product (a b c : ℝ) :
    law a b c 1 1 - law a b c 1 (-1) -
    law a b c (-1) 1 + law a b c (-1) (-1) = 35/8192*c := by
  unfold law
  ring

theorem lower (a b c x y z : ℝ) :
    35/16384 * |c-z| ≤ tv (law a b c) (law x y z) := by
  let p := law a b c
  let q := law x y z
  have h : 35/8192*(c-z) = (p 1 1-q 1 1) - (p 1 (-1)-q 1 (-1)) -
      (p (-1) 1-q (-1) 1) + (p (-1) (-1)-q (-1) (-1)) := by
    unfold p q
    linarith only [product a b c, product x y z]
  change _ ≤ tv p q
  unfold tv
  rcases le_total z c with hz | hz
  · rw [abs_of_nonneg (sub_nonneg.mpr hz)]
    linarith only [h, le_abs_self (p 1 1-q 1 1), neg_le_abs (p 1 (-1)-q 1 (-1)),
      neg_le_abs (p (-1) 1-q (-1) 1), le_abs_self (p (-1) (-1)-q (-1) (-1))]
  · rw [abs_of_nonpos (sub_nonpos.mpr hz)]
    linarith only [h, neg_le_abs (p 1 1-q 1 1), le_abs_self (p 1 (-1)-q 1 (-1)),
      le_abs_self (p (-1) 1-q (-1) 1), neg_le_abs (p (-1) (-1)-q (-1) (-1))]

theorem sharp (a b c z : ℝ) :
    tv (law a b c) (law a b z) = 35/16384 * |c-z| := by
  have h (u v : ℝ) : law a b c u v - law a b z u v =
      35/32768 * u * v * (c-z) := by unfold law; ring
  unfold tv
  simp only [h, abs_mul, abs_neg, abs_one]
  norm_num
  ring

/-- Unchanged single-output marginals do not imply unchanged joint output. -/
theorem witness :
    let p := law 0 0 1
    let q := law 0 0 (-1/63)
    (∀ u, p u 1 + p u (-1) = q u 1 + q u (-1)) ∧
    (∀ v, p 1 v + p (-1) v = q 1 v + q (-1) v) ∧ tv p q = 35/16128 := by
  intro p q
  refine ⟨?_, ?_, ?_⟩
  · intro u; unfold p q law; ring
  · intro v; unfold p q law; ring
  · unfold p q; rw [sharp]; norm_num

end Distinctions.FourReadout
