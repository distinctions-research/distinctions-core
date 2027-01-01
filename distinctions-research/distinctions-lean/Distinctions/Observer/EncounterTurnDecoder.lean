module

public import Distinctions.Observer.EncounterTurnEnvelope

@[expose] public section

/-!
# One decoder shared by all ordered pairs of input slots

This reduction assumes every ordered pair of gains is tested, including
equal gains. Each response is a scalar product wxy times a common
decoder coefficient in the interval from −1 to 1. Random guessing
supplies coefficient zero and full positive orientation supplies one.
Recovering this scalar model from a physical readout is a separate step.
-/

namespace Distinctions.Observer.EncounterTurn

def Gain (F B L x : ℝ) : Prop := x = F ∨ x = B ∨ x = L

def Guarantees (w F B L q : ℝ) : Prop :=
  ∃ d : ℝ, -1 ≤ d ∧ d ≤ 1 ∧
    ∀ x y, Gain F B L x → Gain F B L y → q ≤ d * (w * (x*y))

variable {w F B L q C : ℝ}

theorem guess (hq : q ≤ 0) : Guarantees w F B L q := by
  refine ⟨0, by linarith, by linarith, ?_⟩
  intro x y _ _
  simpa only [zero_mul] using hq

theorem mixed (hw : 0 ≤ w) (hb : F+B+2*L = 1)
    (hn : F ≤ 0 ∨ B ≤ 0 ∨ L ≤ 0) : Guarantees w F B L q ↔ q ≤ 0 := by
  refine ⟨?_, guess⟩
  rintro ⟨d, _, _, h⟩
  obtain ⟨x,hx,hp⟩ : ∃ x, Gain F B L x ∧ 0 ≤ x := by
    by_cases hf : 0 ≤ F
    · exact ⟨F, .inl rfl, hf⟩
    by_cases hB : 0 ≤ B
    · exact ⟨B, .inr (.inl rfl), hB⟩
    exact ⟨L, .inr (.inr rfl), by linarith⟩
  obtain ⟨y,hy,hm⟩ : ∃ y, Gain F B L y ∧ y ≤ 0 := by
    rcases hn with hF | hB | hL
    · exact ⟨F, .inl rfl, hF⟩
    · exact ⟨B, .inr (.inl rfl), hB⟩
    · exact ⟨L, .inr (.inr rfl), hL⟩
  rcases le_total d 0 with hd | hd
  · exact (h x x hx hx).trans (mul_nonpos_of_nonpos_of_nonneg hd
      (mul_nonneg hw (mul_self_nonneg x)))
  · exact (h x y hx hy).trans (mul_nonpos_of_nonneg_of_nonpos hd
      (mul_nonpos_of_nonneg_of_nonpos hw (mul_nonpos_of_nonneg_of_nonpos hp hm)))

theorem least_gain (F B L : ℝ) :
    Gain F B L (weakest F B L) ∧ ∀ x, Gain F B L x → weakest F B L ≤ x := by
  constructor
  · unfold Gain weakest
    simp only [min_def]
    split_ifs <;> simp
  · intro x hx
    rcases hx with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

theorem unsigned (hw : 0 ≤ w) (hf : 0 ≤ F) (hb : 0 ≤ B) (hl : 0 ≤ L) :
    Guarantees w F B L q ↔ q ≤ w * (weakest F B L)^2 := by
  obtain ⟨hg, hmin⟩ := least_gain F B L
  have hm : 0 ≤ weakest F B L := le_min hf (le_min hb hl)
  rw [sq]
  constructor
  · rintro ⟨d, _, hd, h⟩
    exact (h _ _ hg hg).trans (mul_le_of_le_one_left
      (mul_nonneg hw (mul_self_nonneg _)) hd)
  · intro h
    refine ⟨1, by linarith, le_rfl, ?_⟩
    intro x y hx hy
    rw [one_mul]
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hmin x hx) (hmin y hy) hm (hm.trans (hmin x hx))) hw)

/-- The upper bound permits signed axial gains. The positive branch
uses only the constraints in Feasible. -/
theorem signed_bound (hz : 0 ≤ C) (hw : 0 ≤ w) (hu : w ≤ 1) (hb : F+B+2*L = 1)
    (hc : C = 1-F) (hl : w/27 ≤ L) (hq : Guarantees w F B L q) : q ≤ envelope C := by
  by_cases hn : F ≤ 0 ∨ B ≤ 0 ∨ L ≤ 0
  · apply ((mixed hw hb hn).1 hq).trans
    unfold envelope
    split
    · positivity
    · exact sq_nonneg _
  · push_neg at hn
    exact ((unsigned hw hn.1.le hn.2.1.le hn.2.2.le).1 hq).trans
      (upper_bound ⟨hb, hc, hl, hw, hu, hn.1.le, hn.2.1.le, hn.2.2.le⟩)

/-- The common decoder achieves the same envelope even when competitors
can choose signed gains. The loss is held fixed in the unit interval. -/
theorem signed_sharp (C : ℝ) (hz : 0 ≤ C) (hc : C ≤ 1) :
    (∀ w F B L q, 0 ≤ w → w ≤ 1 → F+B+2*L = 1 → C = 1-F → w/27 ≤ L →
      Guarantees w F B L q → q ≤ envelope C) ∧
    ∃ w F B L, Feasible C w F B L ∧ Guarantees w F B L (envelope C) := by
  refine ⟨fun _ _ _ _ _ => signed_bound hz, ?_⟩
  obtain ⟨w, F, B, L, h, e⟩ := (sharp C hz hc).2
  exact ⟨w, F, B, L, h, (unsigned h.lower h.forward h.reverse h.lateral).2 e.ge⟩

end Distinctions.Observer.EncounterTurn
