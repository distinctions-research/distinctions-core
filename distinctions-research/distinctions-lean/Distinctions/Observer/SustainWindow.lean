module

public import Distinctions.Observer.SustainCohort
public import Distinctions.Observer.SustainExample
public import Distinctions.Observer.SustainDuration

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit
open Law

namespace MixedSites

/-- Full finite statement for 1,024 sites. The last 4,294,767,296
attempts begin only after the turnover audit. -/
theorem billion {I : Type*} [DecidableEq I] [Fintype I] (sites : Fintype.card I = 1024)
    (s : Population I) :
    loss 32 32001024 4294767296 200000 8000000 s 32001024 < (24:ℝ)/10000000000 := by
  have h := sustain (n := 32) (by decide) (I := I) (by rw [sites]; decide)
    1024 8000000 200000 4294767296 s
  unfold missed at h
  rw [sites,show (4294767296:ℕ)+200000=4294967296 by decide] at h
  exact lt_of_le_of_lt h example_risk

theorem billion_sales {I : Type*} [DecidableEq I] (s : Population I)
    (ws : List (Trial I)) (length : ws.length = 4294767296) (z : ℤ)
    (hz : z ≤ 32001024) (paid : 0 ≤ close 32001024 ws s z) :
    1420922091 ≤ deliveries ws s := by
  have := produced ws s hz paid
  omega

theorem weak_lifetime (t : ℕ) {k : ℤ} (hk : 0 ≤ k) (hl : k ≤ 1024) :
    life 1024 t k 32001024 ≤ 512041024 :=
  (insolvency (by decide) t hk hl (by decide)).trans (by norm_num)

end MixedSites
end Distinctions.Observer.Recruit
