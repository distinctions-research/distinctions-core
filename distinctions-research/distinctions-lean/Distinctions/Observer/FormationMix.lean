module

public import Distinctions.Observer.FormationConfidence

@[expose] public section

/-!
# Mixing tests under a partial transpose budget

An effective matter test has budget b if transposing one lab leaves its
spectrum between -b and 1+b. Mixtures average the budgets as well as
the test probabilities.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange.ResourcePair

open Matrix SeparatedRead
open scoped ComplexOrder

theorem scale {I : Type} [Fintype I] {E : Matrix I I ℂ} {r : ℝ}
    (hr : 0 ≤ r) (he : E.PosSemidef) : (r • E).PosSemidef := by
  constructor
  · unfold Matrix.IsHermitian
    rw [conjTranspose_smul,he.1.eq,star_trivial]
  · intro x
    rw [Matrix.smul_mulVec_assoc,dotProduct_smul,Complex.real_smul]
    exact mul_nonneg (Complex.zero_le_real.mpr hr) (he.2 x)

section
variable {I J : Type}
theorem turn_add (E G : Joint I J) : pt (E+G) = pt E + pt G := rfl
theorem turn_sub (E G : Joint I J) : pt (E-G) = pt E - pt G := rfl
theorem turn_scale (r : ℝ) (E : Joint I J) : pt (r • E) = r • pt E := rfl
theorem turn_one [DecidableEq I] [DecidableEq J] : pt (1 : Joint I J) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [pt,Matrix.one_apply,eq_comm]
end

def Ready (b : ℝ) (E : Op) : Prop :=
  E.PosSemidef ∧ (1-E).PosSemidef ∧ (b • (1 : Op) + pt E).PosSemidef ∧
    (b • (1 : Op) + (1 - pt E)).PosSemidef

theorem mix {b c t : ℝ} {E G : Op} (h : Ready b E) (g : Ready c G)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Ready ((1-t)*b + t*c) ((1-t) • E + t • G) := by
  have hu := sub_nonneg.mpr ht'
  refine ⟨(scale hu h.1).add (scale ht g.1),?_,?_,?_⟩
  · convert (scale hu h.2.1).add (scale ht g.2.1) using 1
    module
  · rw [turn_add,turn_scale,turn_scale]
    convert (scale hu h.2.2.1).add (scale ht g.2.2.1) using 1
    module
  · rw [turn_add,turn_scale,turn_scale]
    convert (scale hu h.2.2.2).add (scale ht g.2.2.2) using 1
    module

def Possible (b y z : ℝ) : Prop :=
  ∃ E : Op, Ready b E ∧ mass E = 16*y ∧ singleMass E = 16*z

theorem blend {b c t x y z w : ℝ} (h : Possible b x y) (g : Possible c z w)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Possible ((1-t)*b + t*c) ((1-t)*x+t*z) ((1-t)*y+t*w) := by
  obtain ⟨E,he,he₁,he₂⟩ := h
  obtain ⟨G,hg,hg₁,hg₂⟩ := g
  refine ⟨_,mix he hg ht ht',?_,?_⟩
  · simp only [mass,trace_add,trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul] at *
    rw [he₁,hg₁]
    ring
  · simp only [singleMass,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,Complex.add_re,
      Complex.smul_re,smul_eq_mul] at *
    rw [he₂,hg₂]
    ring

end Distinctions.Observer.FormationExchange.ResourcePair
