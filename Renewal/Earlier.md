# Earlier results on repaired paths and encounters

This guide covers the first 31 modules. See the [current guide](README.md) for the combined verification instructions and counts.

A repair can make every report agree while preserving the complete sequence of earlier errors. In the four-bit construction of *When Repair Extends the Path*, each step transfers one bit to the preceding body. A reader who knows the input carrier, the selected parity and the path order can recover the old errors one by one. The proofs hold for arbitrary finite paths. They also show exactly how many incoming words a reversible repair can accept under a fixed output budget.

Read [the worked examples and open question](Lean_to_Common_World_XXI.md) or start with [the extension and its inverse](GrowingPath.lean). The original papers and offline labs remain in the separate research archives.

## Which hypotheses make each conclusion possible?

| Problem | Lean entry points | Scope |
| --- | --- | --- |
| How many earlier errors can a repaired path retain? | [GrowingPath](GrowingPath.lean) · old_errors, prescribe, downstream, full_capacity | Any finite admitted prefix. The general upper bound uses a common reader and at most half the output states for success. Four of sixteen words attain it for either carrier. |
| Can any fixed number of return tests identify a loop? | [JobLoops](JobLoops.lean) · first_difference, envelope, sharp | Explicit reversible controls can first disagree on traversal r + 1. The integer extremum is proved. Converting it to a time average uses LVIII’s spectral formula. |
| When do different histories have identical transport? | [Encounters](Encounters.lean) · square_criterion, reunion, frame_invariance | Open-chain histories with inverse gates. The guarded cyclic argument assumes preserved carrier order. Eventual meetings remain a separate question. |
| How large must a reversal-compatible answer alphabet be? | [Verdict](Verdict.lean) · no_binary, exactly_six | Under the stated additive transport and Latin constraints there are zero binary tables and six ternary solutions. |
| When does the order of two decisions affect the next repair? | [Chronology](Chronology.lean) · swap, next_answer, reconstruct | Trit arithmetic, fixed surrounding decisions and fixed next inputs. The table reconstruction assumes additivity. |
| Can past observations predict a fresh signed current? | [RepairDirection](RepairDirection.lean) · window, no_adaptive_gain | The sum of payoffs is zero over independent fair draws at every finite horizon, including history-dependent bets. |
| How is current related to the two bank entropies? | [RepairCapacity](RepairCapacity.lean) · entropy_current, strict_gain, neutral | Exact integer identity for uniform successful pairs. The logarithmic interpretation needs distinct symbols and ordinary real logarithms. |
| Does removing idle signs make connected repairs more likely? | [FourFunctions](FourFunctions.lean) → [HistoryCount](HistoryCount.lean) → [ServiceComparison](ServiceComparison.lean) · comparison | Every increasing event, finite graph, free or common-sign boundary, nonnegative rational activity. |
| Can perfect agreement coexist with zero signed current? | [DirectedCurrent](DirectedCurrent.lean) · imbalance, current_comparison → [Components](Components.lean) · correlation | A free component cancels against its reversal. Distinct active sites on it agree. A pinned component has the supplied sign. |

The statements are separate results in specified models. The packet leaves open the Hamiltonian occupation limit, the infinite-volume current transition, spontaneous selection of a common time direction and the physical interpretation of a collision.

