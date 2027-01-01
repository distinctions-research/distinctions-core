module

public import Distinctions.Observer.FormationComparison
public import Distinctions.Observer.FormationExchangeTrace

@[expose] public section

/-!
# A local optimum for excluding exactly one parent

Normalize the equal-flux ensemble by its total weight sixteen. A reader
that never misses a single-parent history must accept at least three
quarters of all pairs if the acceptance effect has positive partial
transpose. A local label comparison meets the bound. Its complementary
outcome therefore excludes one parent as often as any such test can.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange

open Matrix SeparatedRead
open scoped ComplexOrder

theorem available : mass 1 = 16 ∧ singleMass 1 = 6 := by
  norm_num [mass,singleMass,tr_one,tr_F]

theorem complements (E : Op) :
    mass (1 - E) = 16 - mass E ∧ singleMass (1 - E) = 6 - singleMass E := by
  norm_num [mass,singleMass,Matrix.sub_mul,trace_sub,tr_one,tr_F]

theorem joint_read : mass R / 16 = 3/16 ∧ posterior R = 1 ∧ singleMass R / 6 = 1/2 := by
  norm_num [posterior,singleMass,mass,odd,tr_R]

namespace Comparison

theorem distribution :
    mass same = 4 ∧ singleMass same = 0 ∧
    mass different = 12 ∧ singleMass different = 6 := by
  have hc := complements same
  have hs : mass same = 4 := by norm_num [mass,same_trace]
  have he : singleMass same = 0 := by rw [singleMass,trace_mul_comm,excludes]; simp
  exact ⟨hs,he,by rw [different,hc.1,hs]; norm_num,by rw [different,hc.2,he]; norm_num⟩

theorem sharp :
    Separated same ∧ Separated different ∧
    mass same / 16 = 1/4 ∧ posterior same = 0 ∧
    mass different / 16 = 3/4 ∧ posterior different = 1/2 ∧
    singleMass different = singleMass 1 := by
  obtain ⟨hs,he,hd,hf⟩ := distribution
  refine ⟨outcomes.1,outcomes.2,?_⟩
  norm_num [posterior,hs,he,hd,hf,available.2]

theorem robust {E : Op} (h : (pt (1 - E)).PosSemidef) :
    mass E / 16 ≤ 1/4 + singleMass E / 8 := by
  have hb := ppt _ h
  rw [(complements E).1,(complements E).2] at hb
  linarith

/-- The exact optimum for tests which can be implemented by pooling
positive product leaves on both answers. -/
theorem maximum :
    IsGreatest {q : ℝ | ∃ E : Op, Separated E ∧ Separated (1 - E) ∧
      singleMass E = 0 ∧ mass E / 16 = q} (1/4) := by
  constructor
  · exact ⟨same,outcomes.1,outcomes.2,distribution.2.1,sharp.2.2.1⟩
  · rintro q ⟨E,_,h,he,rfl⟩
    simpa [he] using robust h.positive.2

end Comparison
end Distinctions.Observer.FormationExchange
