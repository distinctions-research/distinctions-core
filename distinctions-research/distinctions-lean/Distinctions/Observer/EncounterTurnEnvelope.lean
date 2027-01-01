module

public import Distinctions.Observer.EncounterTurnSector

@[expose] public section

/-!
# Sharp scalar bound for nonnegative gains

At fixed forward loss C the relaxation supplies the balance law,
the unit upper bound on turn weight and its lateral cost. The
objective omits the common propagation factor and normalization.
The maximizer below is a tuple of real numbers. Constructing an
interaction with those gains is a separate question.
-/

noncomputable section

namespace Distinctions.Observer.EncounterTurn

def weakest (F B L : ℝ) := min F (min B L)

structure Feasible (C w F B L : ℝ) : Prop where
  balance : F+B+2*L = 1
  loss : C = 1-F
  cost : w/27 ≤ L
  lower : 0 ≤ w
  upper : w ≤ 1
  forward : 0 ≤ F
  reverse : 0 ≤ B
  lateral : 0 ≤ L

def envelope (C : ℝ) :=
  if C ≤ 3/4 then min 1 (9*C) * C^2 / 9 else (1-C)^2

variable {C w F B L : ℝ}

theorem domain (h : Feasible C w F B L) : 0 ≤ C ∧ C ≤ 1 := by
  constructor <;> linarith [h.balance, h.loss, h.forward, h.reverse, h.lateral]

/-- The branch w ≤ 9C need not hold for a particular law.
Only the product with the square of its weakest gain is bounded. -/
theorem cubic {M : ℝ} (hm : 0 ≤ M) (ht : 3*M ≤ C)
    (hc : 2*w ≤ 27*(C-M)) : w*M^2 ≤ C^3 := by
  have hz : 0 ≤ C := by linarith
  have hd : 0 ≤ C-3*M := by linarith
  have hp : 0 ≤ 2*C^2 + 3*M*C + 3*M*(C-3*M) := by positivity
  linarith only [mul_nonneg hd hp, mul_le_mul_of_nonneg_right hc (sq_nonneg M)]

theorem weak_bounds (h : Feasible C w F B L) :
    0 ≤ weakest F B L ∧ 3 * weakest F B L ≤ C ∧
      2*w ≤ 27*(C-weakest F B L) ∧ weakest F B L ≤ 1-C := by
  have hm : weakest F B L ≤ min B L := min_le_right _ _
  have hb := hm.trans (min_le_left B L)
  have hl := hm.trans (min_le_right B L)
  have hf : weakest F B L ≤ F := min_le_left _ _
  refine ⟨le_min h.forward (le_min h.reverse h.lateral), ?_, ?_, ?_⟩ <;>
    linarith [h.balance, h.loss, h.cost]

theorem upper_bound (h : Feasible C w F B L) :
    w*(weakest F B L)^2 ≤ envelope C := by
  obtain ⟨hm, ht, hc, hf⟩ := weak_bounds h
  have hw := mul_le_mul_of_nonneg_right h.upper (sq_nonneg (weakest F B L))
  have hz := (domain h).1
  unfold envelope
  split
  · rw [min_def]
    split
    · linarith only [hw, mul_self_le_mul_self (by linarith : 0 ≤ 3*weakest F B L) ht]
    · linarith only [cubic hm ht hc]
  · linarith only [hw, mul_self_le_mul_self hm hf]

theorem equal_gains (C : ℝ) (hl : 0 ≤ C) (hu : C ≤ 1) :
    Feasible C (min 1 (9*C)) (1-C) (C/3) (C/3) := by
  constructor
  · ring
  · ring
  · linarith [min_le_right (1 : ℝ) (9*C)]
  · exact le_min (by linarith) (by linarith)
  · exact min_le_left _ _
  all_goals linarith

theorem attained (C : ℝ) :
    min 1 (9*C) * (weakest (1-C) (C/3) (C/3))^2 = envelope C := by
  unfold weakest envelope
  rw [min_self]
  split
  · rw [min_eq_right (by linarith : C/3 ≤ 1-C)]
    ring
  · rw [min_eq_left (by linarith : 1-C ≤ C/3), min_eq_left (by linarith : 1 ≤ 9*C)]
    ring

theorem sharp (C : ℝ) (hl : 0 ≤ C) (hu : C ≤ 1) :
    (∀ w F B L, Feasible C w F B L → w*(weakest F B L)^2 ≤ envelope C) ∧
    ∃ w F B L, Feasible C w F B L ∧ w*(weakest F B L)^2 = envelope C :=
  ⟨fun _ _ _ _ h => upper_bound h, _, _, _, _, equal_gains C hl hu, attained C⟩

end Distinctions.Observer.EncounterTurn
