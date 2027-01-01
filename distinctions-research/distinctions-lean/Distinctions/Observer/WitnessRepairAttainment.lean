module

public import Distinctions.Observer.WitnessRepairTrack

@[expose] public section

/-!
# Realizing the optimal losses with a reversible meeting

Keep the k occupied indices but let every pending word advance the
index exactly once. After a dirty launch, k quiet observations are
followed by the bad predecessor and the launch itself. This statement
holds on every finite diagonal of the original grid. The phase advances
internally. No external step counter drives the update.
-/

namespace Distinctions.Observer.WitnessRepair.Fixed
open Window.Cycle Stage Label

variable (n : ℕ)

def gate := dictionary (origin n) (fun _ => cycle n)

def readStage (j : ℕ) : Stage (Fin (n+1)) :=
  if j = 0 then start else if ht : j < n+2 then
    passing ⟨j-1, by omega⟩ else finish

theorem turn (j : Phase (n+1)) (y : Word) :
    step (origin n) (fun _ => cycle n) y (readStage n j.val) =
      readStage n (j+1).val := by
  have v : (j+1).val = (j.val+1) % (n+3) := by
    rw [Fin.val_add]
    rfl
  rw [v]
  have hj : j.val < n+3 := j.isLt
  by_cases last : j.val = n+2
  · rw [last, Nat.mod_self, readStage, if_neg (by omega), dif_neg (by omega)]
    rfl
  rw [Nat.mod_eq_of_lt (by omega)]
  by_cases initial : j.val = 0
  · rw [initial, readStage, if_pos rfl, readStage, if_neg (by omega), dif_pos (by omega)]
    rfl
  rw [readStage, if_neg initial, dif_pos (by omega), readStage, if_neg (by omega), step]
  by_cases endPass : j.val = n+1
  · rw [dif_neg (by omega), if_pos]
    change up n _ = origin n
    rw [up, dif_neg (by dsimp; omega)]
    rfl
  · rw [dif_pos (by omega), if_neg]
    · apply congrArg passing
      change up n _ = _
      rw [up, dif_pos (by dsimp; omega)]
      apply Fin.ext
      dsimp
      omega
    · change up n _ ≠ origin n
      rw [up, dif_pos (by dsimp; omega)]
      intro eq
      have h := congrArg Fin.val eq
      dsimp [origin] at h
      omega

def state (r : Color) (j : Phase (n+1)) :=
  present (origin n) r (readStage n j.val)

theorem progress (r : Color) (j : Phase (n+1)) (y : Word) :
    nextPair (gate n) (state n r j).1 y (state n r j).2 = state n r (j+1) := by
  unfold state gate
  rw [stage_transport, turn]

theorem success (r : Color) (j : Phase (n+1)) :
    (state n r j).1 = zero ↔ j ≠ 0 ∧ j+1 ≠ 0 := by
  have hj : j.val < n+3 := j.isLt
  have v : (j+1).val = (j.val+1) % (n+3) := by rw [Fin.val_add]; rfl
  have last : j+1 = 0 ↔ j.val = n+2 := by
    rw [Fin.ext_iff, v]
    by_cases z : j.val = n+2
    · rw [z, Nat.mod_self]; simp
    rw [Nat.mod_eq_of_lt (by omega), Fin.val_zero]
    omega
  have z : j = 0 ↔ j.val = 0 := Fin.ext_iff
  simp only [state, readStage, ne_eq, last, z]
  split
  · simp [present, nonzero, *]
  · rename_i nonz
    split
    · rename_i upper
      exact ⟨fun _ => ⟨nonz, Nat.ne_of_lt upper⟩, fun _ => rfl⟩
    · simp [present, reflect, nonzero]; omega

/-- Arbitrary initial data away from the marked packet do not affect
this diagonal's sequence of successes and failures. -/
theorem run (B : ℕ → Visit (Label (Fin (n+1)))) (i d : ℕ) (r : Color)
    (launch : (err (B i), (B i).h) = (val r,idle)) :
    follow (gate n) B i 0 d = state n r d := by
  induction d with
  | zero => exact launch
  | succ d ih => rw [follow, ih, progress, Nat.cast_succ]

theorem realize (B : ℕ → Visit (Label (Fin (n+1)))) (i d : ℕ) (r : Color)
    (launch : (err (B i), (B i).h) = (val r,idle)) (available : d ≤ i) :
    err (grid (gate n) B (i-d) (2*d)) = zero ↔
      (path (n+1) 0).bad d = 0 := by
  have h := run n B i d r launch
  rw [diagonal _ _ _ _ _ available] at h
  dsimp only at h
  rw [Nat.zero_add] at h
  have t := congrArg Prod.fst h
  dsimp only at t
  rw [t, success]
  simp [path, flag, Nat.cast_succ]

end Distinctions.Observer.WitnessRepair.Fixed
