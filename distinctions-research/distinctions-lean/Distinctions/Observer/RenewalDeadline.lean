module

public import Distinctions.Observer.RenewalCrossing

@[expose] public section

/-!
# Two directions, one clock

In any five meetings of a fixed upper shell, three of the meetings
lie in a single complete epoch. The lower colors include both values
on those three. Moving the update by even one stroke can destroy the
opposite direction of service.
-/

namespace Distinctions.Observer.Renewal.Sweep

theorem three (b : Bool) (j : ℤ) : ∃ k, j ≤ k ∧ k < j+3 ∧ lower k = b := by
  cases b
  · refine ⟨3*((j+2)/3),by omega,by omega,by simp [lower]⟩
  · refine ⟨3*((j+1)/3)+1,by omega,by omega,?_⟩
    simp [lower]; omega

theorem upper_deadline (q : Choices) (i j : ℤ) :
    ∃ k, j ≤ k ∧ k < j+5 ∧ meet q i k := by
  let n := (i+j+1)/3
  obtain ⟨k,hk,hl,hb⟩ := three (stable (q n) i) (3*n+1-i)
  have he : (i+k-1)/3 = n := by omega
  refine ⟨k,by dsimp [n] at *; omega,by dsimp [n] at *; omega,(same _ _ _).mpr ?_⟩
  unfold upper
  rw [he,hb]

structure Timely (src : ℤ → Tape) (client : Tape) (gate : ℤ → ℤ → Prop) : Prop where
  compatible : ∀ i j, gate i j → src (i+j) i = client j
  up : ∀ i j, ∃ k, j ≤ k ∧ k < j+5 ∧ gate i k
  down : ∀ i j, ∃ k, i ≤ k ∧ k < i+5 ∧ gate k j

theorem deadlines (q : Choices) : Timely (upper q) lower (meet q) :=
  ⟨fun i j => (same q i j).mp,upper_deadline q,lower_deadline q⟩

/-- The mobile pair changes from right to left after stroke 13.
At lower shell 1 the moving scan visits 10 through 14 on strokes
11 through 15. Both pictures separately pass the spatial tests. -/
def late (t : ℤ) := stable (fun k => decide (k%23 = 4 ∧ 13 < t))

theorem missed : ∀ k : Fin 5,
    late (11+k.val) (10+k.val) ≠ lower 1 := by decide

theorem snapshot_gap :
    (∀ t, MotionRank.Service (late t) lower (MotionRank.gate (late t) lower)) ∧
    ∀ gate, ¬ Timely late lower gate := by
  refine ⟨fun _ => (MotionRank.operates _ _).mpr ⟨true,(snapshot _).stock,bottom⟩,?_⟩
  intro gate h
  obtain ⟨k,hk,hu,hit⟩ := h.down 10 1
  have hg := h.compatible _ _ hit
  let r : Fin 5 := ⟨(k-10).toNat,by omega⟩
  apply missed r
  rwa [show (11:ℤ)+r.val = k+1 by dsimp [r]; omega,
      show (10:ℤ)+r.val = k by dsimp [r]; omega]

end Distinctions.Observer.Renewal.Sweep
