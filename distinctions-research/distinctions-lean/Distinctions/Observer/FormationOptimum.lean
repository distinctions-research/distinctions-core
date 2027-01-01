module

public import Distinctions.Observer.FormationPossible
public import Distinctions.Observer.FormationPPT

@[expose] public section

/-!
# Exact optimum over enlarged PPT measurements

The first result quantifies over matrices on the two enlarged labs.
No local implementation of such matrices is assumed. A second result
scores both right answers, including trials in which the readers
correctly declined to report a single parent.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange.ResourcePair

open Matrix SeparatedRead FormationCurve
open scoped ComplexOrder

variable (K : Type) [Fintype K] [DecidableEq K] [Nonempty K]

theorem realize {y z : ℝ} (h : Possible (((Fintype.card K : ℝ)-1)/2) y z) :
    ∃ T : Test K, PPT T ∧ reports T = y ∧ hits T = z := by
  obtain ⟨E,he,ha,hb⟩ := h
  have hk : 0 < (Fintype.card K : ℝ) := by positivity
  refine ⟨supply E K,supply_valid he,?_,?_⟩
  · rw [reports,effective,mass,trace_smul,Complex.smul_re,smul_eq_mul]
    unfold mass at ha
    rw [ha,div_eq_iff (by positivity)]
    ring
  · rw [hits,effective,singleMass,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul]
    unfold singleMass at hb
    rw [hb,div_eq_iff (by positivity)]
    ring

theorem optimum {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    IsGreatest {z : ℝ | ∃ T : Test K, PPT T ∧ reports T = y ∧ hits T = z}
      (V (min (Fintype.card K) 3) y) := by
  constructor
  · apply realize K
    have hn : 1 ≤ min (Fintype.card K) 3 :=
      le_min Fintype.card_pos (by decide)
    apply enlarge (lift_counts hn (min_le_right _ _) (attainable hn (min_le_right _ _) h0 h1))
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      (Nat.cast_le.mpr (min_le_left _ _)) _) (by norm_num)
  · rintro z ⟨T,⟨a,b,c,d⟩,rfl,rfl⟩
    exact frontier a b c d

/-- A correct positive or a correct negative on the selected ensemble. -/
def accuracy {J : Type} [Fintype J] [DecidableEq J] (T : Test J) : ℝ :=
  hits T + (5/8 - (reports T - hits T))

theorem decision :
    IsGreatest {q : ℝ | ∃ T : Test K, PPT T ∧ accuracy T = q}
      (5/8 + certainYield (min (Fintype.card K) 3)) := by
  let k := min (Fintype.card K) 3
  have hn : 1 ≤ k := le_min Fintype.card_pos (by decide)
  have hu : k ≤ 3 := min_le_right _ _
  constructor
  · have h := lift_counts hn hu (corners hn hu).1
    have h' : ((k:ℝ)-1)/2 ≤ ((Fintype.card K : ℝ)-1)/2 :=
      div_le_div_of_nonneg_right (sub_le_sub_right
        (Nat.cast_le.mpr (min_le_left _ _)) _) (by norm_num)
    obtain ⟨T,ht,he,hf⟩ := realize K (enlarge h h')
    exact ⟨T,ht,by rw [accuracy,he,hf]; unfold k; ring⟩
  · rintro q ⟨T,⟨a,b,c,d⟩,rfl⟩
    have h := (le_min_iff.mp (le_min_iff.mp (frontier a b c d)).2).1
    unfold accuracy certainYield
    linarith

end Distinctions.Observer.FormationExchange.ResourcePair
