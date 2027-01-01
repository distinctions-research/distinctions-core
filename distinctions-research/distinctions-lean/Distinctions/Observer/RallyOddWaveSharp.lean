module

public import Distinctions.Observer.RallyOddWave

@[expose] public section

/-!
# Reading a wider interval in the middle of the experiment

Each additional pair of dates lets the observer recover r more wave
values on either side. This recovery works for any initial line.

In particular the same launch, one moving pulse, attains the reversible
size bound for every width and every horizon. The alphabet consists of
2r+2 bits. The rule is autonomous and has radius r in both directions.
-/

namespace Distinctions.Observer.RallyTwin.Odd.Wave

variable {r w T n : Nat} {f g : Int → State r}

/-- At a fixed center the neighboring XOR is the temporal XOR. -/
theorem neighbors (f : Int → State r) (t : Nat) (ht : 0 < t) (x : Int) :
    (value f t (x-r) ^^ value f t (x+r)) =
    (value f (t-1) x ^^ value f (t+1) x) := by
  cases t with
  | zero => omega
  | succ t =>
    rw [equation, Nat.succ_sub_one]
    exact (show ∀ a b : Bool, b = (a ^^ (a ^^ b)) from by decide) _ _

/-- After recovering one band, take the temporal XOR one radius
inside its boundary. The outer unknown is the only missing term. -/
theorem Seen.reconstruct (h : Seen w T f g) (hw : 0 < w) (j t : Nat)
    (early : j ≤ t) (late : t+j < T) (x : Int)
    (lo : -(↑((j+1)*r) : Int) ≤ x) (hi : x < (w : Int) + ↑((j+1)*r)) :
    value f t x = value g t x := by
  induction j generalizing t x with
  | zero =>
    rw [Nat.zero_add, Nat.one_mul] at lo hi
    exact h.band hw t late x lo hi
  | succ j ih =>
    have inner (y : Int)
        (a : -(↑((j+1)*r) : Int) ≤ y) (b : y < (w : Int) + ↑((j+1)*r)) :
        (value f t (y-r) ^^ value f t (y+r)) =
        (value g t (y-r) ^^ value g t (y+r)) := by
      rw [neighbors _ _ (by omega), neighbors _ _ (by omega),
        ih (t-1) (by omega) (by omega) y a b,
        ih (t+1) (by omega) (by omega) y a b]
    have size : (r : Int) ≤ ↑((j+1)*r) := by
      rw [Nat.succ_mul, Int.natCast_add]
      omega
    rw [Nat.succ_mul (j+1), Int.natCast_add] at lo hi
    by_cases left : x < -(↑((j+1)*r) : Int)
    · have same := inner (x+r) (by omega) (by omega)
      rw [Int.add_sub_cancel,
        ih t (by omega) (by omega) (x+r+r) (by omega) (by omega),
        Bool.xor_comm (value g t x), Bool.xor_comm (value f t x)] at same
      exact xor_cancel same
    by_cases right : (w : Int) + ↑((j+1)*r) ≤ x
    · have same := inner (x-r) (by omega) (by omega)
      rw [Int.sub_add_cancel,
        ih t (by omega) (by omega) (x-r-r) (by omega) (by omega)] at same
      exact xor_cancel same
    exact ih t (by omega) (by omega) x (by omega) (by omega)

theorem history (pos : 0 < n) (m : Nat) (z : Fin n → State r)
    (h : (experiment r w).diary ((),f) T =
      (experiment r w).ringDiary pos m ((),z) T) :
    Seen w T f (liftRing pos m z) := by
  rw [unroll] at h
  intro t ht i
  have e := congrArg (fun a => a.2 i) (congrFun h (⟨t,by omega⟩ : Fin (T+1)))
  simpa only [Protocol.diary, view, running] using e

theorem period (pos : 0 < n) (m : Nat) (z : Fin n → State r)
    (t : Nat) (x : Int) :
    field (liftRing pos m z) t (x+n) = field (liftRing pos m z) t x := by
  induction t generalizing x with
  | zero =>
    unfold liftRing
    simp only [field]
    apply congrArg z
    rw [show x+n+m = x+m+n by omega]
    apply Fin.ext
    simp [wrap, Int.add_emod]
  | succ t ih =>
    simp only [field, act]
    apply congrArg step
    funext d
    rw [show x+n+d.val = x+d.val+n by omega, ih]

/-- One fixed four-bit rule at radius one, or 2r+2 bits in general.
The law and the launch are independent of both width and horizon. -/
theorem sharp (hw : 0 < w) (r T : Nat) (pos : 0 < n) (m : Nat)
    (q : Unit) (z : Fin n → State r)
    (h : (experiment r w).diary ((),pulse r) T =
      (experiment r w).ringDiary pos m (q,z) T) :
    w + 2*(((T+1)/2)*r) ≤ n := by
  cases q
  have obs := history pos m z h
  by_cases small : n < w + 2*(((T+1)/2)*r)
  · have echo := period pos m z
    by_cases zero : T = 0
    · subst T
      have short : n < w := by simpa using small
      have cycle := echo 0 0
      rw [Int.zero_add] at cycle
      have l := obs 0 (by omega) ⟨0,hw⟩
      have u := obs 0 (by omega) ⟨n,short⟩
      have same : pulse r n = pulse r 0 := u.trans (cycle.trans l.symm)
      have bad := congrArg State.old same
      simp [pulse] at bad
      omega
    let k := (T-1)/2
    have time : k+k < T := by dsimp [k]; omega
    have see := obs.reconstruct hw k k (Nat.le_refl k) time
    rw [show (T+1)/2 = k+1 by dsimp [k]; omega] at small
    let x := -(↑((k+1)*r) : Int)
    have l := see x (by omega) (by omega)
    have u := see (x+n) (by omega) (by omega)
    have same : value (pulse r) k (x+n) = value (pulse r) k x :=
      u.trans ((congrArg State.now (echo k x)).trans l.symm)
    rw [(moving r k _).2, (moving r k _).2,
      show x+n+↑((k+1)*r) = (n : Int) by dsimp [x]; omega,
      show x+↑((k+1)*r) = 0 by dsimp [x]; omega] at same
    simp at same
    omega
  · omega

end Distinctions.Observer.RallyTwin.Odd.Wave
