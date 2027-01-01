module

public import Distinctions.Observer.PersistenceGradient
public import Distinctions.Physics.SpeedHelstrom
public import Distinctions.Physics.Correlated

@[expose] public section

/-!
# Detecting entanglement from a mismatch of exchange orders

The observable ranges from −16 to 4. Rescaling it gives a binary
experiment whose distinguishing bias bounds the trace distance to
every state with positive partial transpose.
-/

noncomputable section
namespace Distinctions.Observer.PersistenceGradient

open Matrix Equiv SeparatedRead FiniteMatrixQuantum
open scoped ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def witness (p : Perm J) (S : J → Perm I) : Joint I J :=
  reverse p S - (4:ℝ) • first p S

theorem interval (p : Perm J) (S : J → Perm I) :
    ((16:ℝ) • (1 : Joint I J) + witness p S).PosSemidef ∧
    ((4:ℝ) • (1 : Joint I J) - witness p S).PosSemidef := by
  have hg : (first p S).PosSemidef := by
    rw [first,gram _ (unitary p S).2]
    exact posSemidef_conjTranspose_mul_self _
  have hG : ((4:ℝ) • (1 : Joint I J) - first p S).PosSemidef := by
    rw [first,ceiling _ (unitary p S).2]
    exact posSemidef_conjTranspose_mul_self _
  have hd : (reverse p S).PosSemidef := by
    rw [reverse,gram _ (unitary _ _).2]
    exact posSemidef_conjTranspose_mul_self _
  have hD : ((4:ℝ) • (1 : Joint I J) - reverse p S).PosSemidef := by
    rw [reverse,ceiling _ (unitary _ _).2]
    exact posSemidef_conjTranspose_mul_self _
  constructor
  · convert hd.add (Physics.psd_scale hG (by norm_num : (0:ℝ) ≤ 4)) using 1
    unfold witness
    module
  · convert hD.add (Physics.psd_scale hg (by norm_num : (0:ℝ) ≤ 4)) using 1
    unfold witness
    module

theorem test (p : Perm J) (S : J → Perm I) :
    Binary ((1/10:ℝ) • (witness p S + (6:ℝ) • (1 : Joint I J))) := by
  constructor
  · convert Physics.psd_scale (interval p S).1 (by norm_num : (0:ℝ) ≤ 1/10) using 1
    module
  · convert Physics.psd_scale (interval p S).2 (by norm_num : (0:ℝ) ≤ 1/10) using 1
    module

/-- Any positive score gives an explicit distance certificate. -/
theorem separation {ρ σ : Joint I J} (hr : Density ρ) (ht : Density σ)
    (hp : (pt σ).PosSemidef) (p : Perm J) (S : J → Perm I)
    (hs : ∀ x, (S x).symm = S x) :
    mean ρ (witness p S) / 20 ≤ Physics.traceDistance hr ht := by
  have h := Physics.trace_bound hr ht (test p S)
  have hn : mean σ (witness p S) ≤ 0 := by
    rw [witness,mean_sub,mean_smul]
    exact sub_nonpos.mpr (ppt ht hp p S hs)
  simp only [mean_smul,mean_add,hr.mean_one,ht.mean_one] at h
  linarith

end Distinctions.Observer.PersistenceGradient
