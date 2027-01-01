module

public import Distinctions.TwoDeletions.Optimum
public import TuzaSetPair.Statements

public section

namespace Distinctions.TwoDeletions

/-- Bai's and our critical hypergraphs have the same three defining properties. -/
theorem critical_iff_bai {V : Type} [DecidableEq V] {H : Finset (Finset V)} {t : ℕ} :
    Critical H t ↔ SetPair.IsCritical H t :=
  ⟨fun h => ⟨h.exists_eq, h.le_card, h.erase⟩, fun h => ⟨h.exists_eq, h.le_card, h.erase⟩⟩

/-- Bai's theorem for all ranks at least two, expressed in the local definitions. -/
theorem bai_vmax_three {d : ℕ} (hd : 2 ≤ d) : VmaxThree d := by
  have h : criticalSizes d 3 = SetPair.criticalSizes d 3 := by
    ext n
    simp only [criticalSizes, SetPair.criticalSizes, Set.mem_ofPred_eq, critical_iff_bai]
  unfold VmaxThree
  rw [h]
  exact SetPair.vmax_three hd

end Distinctions.TwoDeletions
