module

public import Distinctions.Observer.EncounterCycleRate

@[expose] public section

/-!
# A finite separation at sixteen spins

Report counts before normalization so that the comparisons use
only integers. The denominator for doubleErrors is 2*(2^n)^2.
The four-visit column uses the disk lower bound with denominator
4*(2^n)^2 instead.
-/

namespace Distinctions.Observer.EncounterCycle

set_option maxHeartbeats 1500000 in
theorem twelve : (deficit 6 12, badSix 12, flipped 12) = (68,130,54) := by
  simp only [deficit,badSix,flipped,mass,ready,copies,Nat.choose_eq_descFactorial_div_factorial]
  decide

set_option maxHeartbeats 1500000 in
theorem sixteen : deficit 4 16 = 3822 ∧ badFive 16 = 1352 ∧
    badSix 16 = 670 ∧ flipped 16 = 26 := by
  simp only [deficit,badFive,badSix,flipped,mass,ready,copies,Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem comparison :
    doubleErrors (oneBody6 16) < doubleErrors (oneBody5 16) ∧
    2*doubleErrors (oneBody5 16) < 4*2^16*deficit 4 16 - (deficit 4 16)^2 := by
  obtain ⟨hf,hg,hb,ht⟩ := sixteen
  have g := order_six (show 4 ≤ 16 by decide)
  rw [ht,hb] at g
  rw [order_five (show 4 ≤ 16 by decide),hg,hf]
  omega

end Distinctions.Observer.EncounterCycle
