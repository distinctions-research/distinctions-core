module

public import Distinctions.Observer.RallyTwin

@[expose] public section

/-!
# How small can the finite twin be?

One protocol reads each source bit in the backward cone. On the first
step it copies a neighborhood onto tracks. Each later step carries the
tracks in opposite directions at full speed. The readout never looks
outside the window. The track contents at launch can be arbitrary.

The lower bound is for rings using this same protocol. The construction
uses three controller states and a finite alphabet for every radius.
-/
namespace Distinctions.Observer.RallyTwin

variable {A Q : Type} {r w n : Nat}

/-- Unrolling an actual ring gives a periodic line with the same diary. -/
theorem unroll (p : Protocol A Q r w) (pos : 0 < n) (m : Nat) (q : Q)
    (z : Fin n → A) (T : Nat) :
    p.ringDiary pos m (q,z) T = p.diary (q,liftRing pos m z) T := by
  have eq (t : Nat) :
      ((p.circle pos m (q,z) t).1, liftRing pos m (p.circle pos m (q,z) t).2) =
        p.run (q,liftRing pos m z) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Protocol.run, ← ih, Protocol.circle]
      apply Prod.ext
      · rfl
      funext x
      simp only [Protocol.step, Protocol.ringStep, liftRing, move]
      apply congrArg
      funext d
      rw [show x+m+d.val = x+d.val+m by omega]
  funext t
  unfold Protocol.ringDiary Protocol.diary
  rw [← eq]

namespace Sweep

abbrev Cell (r : Nat) := Bool × (Offset r → Bool)

def speed (d : Offset r) : Offset r :=
  if d.val < 0 then ⟨-(r : Int), by omega⟩ else ⟨r, by omega⟩

def readAll (r w : Nat) : Protocol (Cell r) (Option Bool) r w where
  choose q _ := some q.isNone
  update phase near :=
    (false, fun d => if phase = some true then (near d).1 else (near (speed d)).2 d)

def state (w : Nat) (f : Int → Cell r) (t : Nat) := (readAll r w).run (none,f) t

theorem started (f : Int → Cell r) (w t : Nat) :
    (state w f (t+1)).1.isNone = false := rfl

theorem track (f : Int → Cell r) (w t : Nat) (x : Int) (d : Offset r) :
    ((state w f (t+1)).2 x).2 d = (f (x+d.val+t*(speed d).val)).1 := by
  induction t generalizing x with
  | zero =>
    change (f (x+d.val)).1 = _
    simp
  | succ t ih =>
    change ((state w f (t+1)).2 (x+(speed d).val)).2 d = _
    rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    congr 2
    omega

/-- Equality of the entire observed history recovers all the bits, including
those between successive fronts when the speed is greater than one. -/
theorem recover (hw : 0 < w) (f g : Int → Cell r) (T : Nat)
    (seen : ∀ t ≤ T, ∀ i : Fin w, (state w f t).2 i.val = (state w g t).2 i.val)
    (x : Int) (lo : -((T*r : Nat) : Int) ≤ x) (hi : x < (w : Int) + ↑(T*r)) :
    (f x).1 = (g x).1 := by
  induction T with
  | zero =>
    simp only [Nat.zero_mul, Int.natCast_zero] at lo hi
    have h := congrArg Prod.fst (seen 0 (by omega) ⟨x.toNat, by omega⟩)
    change (f (x.toNat : Int)).1 = (g (x.toNat : Int)).1 at h
    rwa [Int.toNat_of_nonneg (by omega)] at h
  | succ t ih =>
    rw [Nat.succ_mul, Int.natCast_add] at lo hi
    have read (i : Fin w) (d : Offset r)
        (target : (i.val : Int) + d.val + (t : Int)*(speed d).val = x) :
        (f x).1 = (g x).1 := by
      have e := congrArg (fun c : Cell r => c.2 d) (seen (t+1) (by omega) i)
      change ((state w f (t+1)).2 i.val).2 d = ((state w g (t+1)).2 i.val).2 d at e
      rwa [track, track, target] at e
    by_cases left : x < -((t*r : Nat) : Int)
    · let d : Offset r := ⟨x + ↑(t*r), by omega⟩
      apply read ⟨0,hw⟩ d
      have dir : (speed d).val = -(r : Int) := by
        simp only [speed, if_pos (show d.val < 0 by dsimp [d]; omega)]
      rw [dir, Int.mul_neg, ← Int.natCast_mul]
      dsimp [d]
      omega
    by_cases right : (w : Int) + ↑(t*r) ≤ x
    · let d : Offset r := ⟨x - ↑(t*r) - (w-1 : Nat), by omega⟩
      apply read ⟨w-1, by omega⟩ d
      have dir : (speed d).val = r := by
        simp only [speed, if_neg (show ¬ d.val < 0 by dsimp [d]; omega)]
      rw [dir, ← Int.natCast_mul]
      dsimp [d]
      omega
    exact ih (fun i h => seen i (by omega)) (by omega) (by omega)

def pulse (r T : Nat) (x : Int) : Cell r :=
  (decide (x = -((T*r : Nat) : Int)), fun _ => false)

/-- A single launch for each deadline excludes every shorter ring, even
when its entire initial configuration and window origin can be chosen. -/
theorem sharp (hw : 0 < w) (T : Nat) (pos : 0 < n) (m : Nat) (q : Option Bool) (z : Fin n → Cell r)
    (matchAll : (readAll r w).diary (none,pulse r T) T =
      (readAll r w).ringDiary pos m (q,z) T) :
    w + 2*(T*r) ≤ n := by
  have hq : none = q := congrArg Prod.fst (congrFun matchAll (⟨0, by omega⟩ : Fin (T+1)))
  subst q
  rw [unroll] at matchAll
  have h := recover hw (pulse r T) (liftRing pos m z) T
    (fun t ht i => congrArg (fun a => (a.2 i))
      (congrFun matchAll (⟨t, by omega⟩ : Fin (T+1))))
  apply Classical.byContradiction
  intro short
  let x := -((T*r : Nat) : Int)
  have a := h x (by omega) (by omega)
  have b := h (x+n) (by omega) (by omega)
  have eq : wrap pos (x+n+m) = wrap pos (x+m) := by
    rw [show x+n+m = x+m+n by omega]
    apply Fin.ext
    simp [wrap, Int.add_emod]
  unfold liftRing at a b
  rw [eq, ← a] at b
  simp [pulse, x] at b
  omega

end Sweep
end Distinctions.Observer.RallyTwin
