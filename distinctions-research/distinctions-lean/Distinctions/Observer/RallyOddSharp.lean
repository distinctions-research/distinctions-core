module

public import Distinctions.Observer.RallyOdd

@[expose] public section

/-!
# The odd-horizon lower bound for reversible experiments

A shift pulse rules out n < w+(2k+1)r. To exclude the remaining r sizes
we compare the farthest left source read by the first site with each of
the r right sources read by the last site. In the line experiment these
source bits differ. In a shorter ring two of them are a single bit.
-/

namespace Distinctions.Observer.RallyTwin.Odd

variable {r w k n T : Nat}

def Seen (w k T : Nat) (f g : Int → Cell r) : Prop :=
  ∀ t ≤ T, ∀ i : Fin w, board w k f t i.val = board w k g t i.val

theorem lane {a : Nat} (h : a < T*r) :
    ∃ t < T, ∃ d : Fin r, a = t*r + d.val := by
  induction T with
  | zero => simp at h
  | succ T ih =>
    by_cases b : a < T*r
    · obtain ⟨t,lt,d,e⟩ := ih b
      exact ⟨t,by omega,d,e⟩
    rw [Nat.succ_mul] at h
    exact ⟨T,by omega,⟨a-T*r,by omega⟩,by dsimp; omega⟩

variable {f g : Int → Cell r}

theorem Seen.shift (h : Seen w k T f g) (hw : 0 < w) (hr : 0 < r)
    (a : Nat) (ha : a < w + T*r) : ∃ d, (f a).shift d = (g a).shift d := by
  by_cases inside : a < w
  · let d : Fin r := ⟨0,hr⟩
    exact ⟨d,congrArg (fun c : Cell r => c.shift d) (h 0 (by omega) ⟨a,inside⟩)⟩
  obtain ⟨t,ht,d,e⟩ := lane (r := r) (T := T) (a := a-w) (by omega)
  let x : Fin w := ⟨w-1,by omega⟩
  have j : (x.val : Int) + ↑(t*r) + d.val + 1 = a := by dsimp [x]; omega
  have obs := h (t+1) ht x
  have same := congrArg (fun c : Cell r => c.shift d) obs
  change (board w k f (t+1) x.val).shift d = (board w k g (t+1) x.val).shift d at same
  rw [sweep, sweep, j] at same
  exact ⟨d,same⟩

theorem Seen.source (h : Seen w k T f g) (late : 2*k+1 ≤ T)
    (x : Fin w) (side : Bool) (d : Fin r) :
    (f (target k x.val side d)).source = (g (target k x.val side d)).source := by
  have start : f x.val = g x.val := h 0 (by omega) x
  have same := congrArg (fun c : Cell r => c.probe side d) (h _ late x)
  change (board w k f (2*k+1) x.val).probe side d =
      (board w k g (2*k+1) x.val).probe side d at same
  rw [echo, echo, start] at same
  cases e : (g x.val).probe side d <;> simp [e] at same <;> exact same

/-- One marked source and a pulse on every shift track. -/
def launch (r k : Nat) (x : Int) : Cell r where
  source := decide (x = -(↑((k+1)*r) : Int))
  shift _ := decide (x = 0)
  probe _ _ := false

def Periodic (n : Nat) (g : Int → Cell r) : Prop := ∀ x : Int, g (x+n) = g x

theorem periodic_lift (pos : 0 < n) (m : Nat) (z : Fin n → Cell r) :
    Periodic n (liftRing pos m z) := by
  intro x
  unfold liftRing
  apply congrArg z
  rw [show x+n+m = x+m+n by omega]
  apply Fin.ext
  simp [wrap, Int.add_emod]

theorem shift_bound (hw : 0 < w) (hr : 0 < r) (pos : 0 < n)
    (per : Periodic n g) (h : Seen w k T (launch r k) g) :
    w + T*r ≤ n := by
  by_cases small : n < w + T*r
  · obtain ⟨d,seen⟩ := h.shift hw hr n small
    have origin : launch r k 0 = g 0 := h 0 (by omega) ⟨0,hw⟩
    have cycle := per 0
    rw [Int.zero_add] at cycle
    rw [cycle, ← origin] at seen
    simp [launch] at seen
    omega
  · omega

theorem left_target (hr : 0 < r) (k : Nat) :
    target k 0 false (⟨r-1,by omega⟩ : Fin r) = -(↑((k+1)*r) : Int) := by
  simp only [target, speed, ray, Bool.false_eq_true, if_false, Int.mul_neg,
    ← Int.natCast_mul, Nat.succ_mul, Int.natCast_add]
  omega

theorem right_target (hw : 0 < w) (k : Nat) (d : Fin r) :
    target k (↑(w-1 : Nat)) true d = (w : Int) + ↑(k*r) + d.val := by
  simp only [target, speed, ray, if_true, ← Int.natCast_mul]
  omega

theorem echo_bound (hw : 0 < w) (hr : 0 < r) (per : Periodic n g)
    (h : Seen w k T (launch r k) g) (late : 2*k+1 ≤ T)
    (base : w + (2*k+1)*r ≤ n) : w + 2*((k+1)*r) ≤ n := by
  by_cases short : n < w + 2*((k+1)*r)
  · rw [Nat.succ_mul, Nat.mul_assoc] at base
    rw [Nat.succ_mul k r] at short
    let d : Fin r := ⟨n - (w + 2*(k*r) + r), by omega⟩
    let L := -(↑((k+1)*r) : Int)
    let R := (w : Int) + ↑(k*r) + d.val
    have eq : L+n = R := by
      dsimp [L, R, d]
      rw [Nat.succ_mul, Int.natCast_add]
      omega
    have l := h.source late ⟨0,hw⟩ false (⟨r-1,by omega⟩ : Fin r)
    have u := h.source late ⟨w-1,by omega⟩ true d
    simp only [Int.natCast_zero, left_target hr] at l
    simp only [right_target hw] at u
    have c : g R = g L := eq ▸ per L
    change (launch r k L).source = (g L).source at l
    change (launch r k R).source = (g R).source at u
    rw [c, ← l] at u
    have different : R ≠ L := by omega
    change decide (R = L) = decide (L = L) at u
    simp [different] at u
  · omega

theorem unroll_seen (f : Int → Cell r) (pos : 0 < n) (m q : Nat) (z : Fin n → Cell r)
    (matchAll : (experiment r w k).diary (0,f) T =
      (experiment r w k).ringDiary pos m (q,z) T) :
    Seen w k T f (liftRing pos m z) := by
  have hq : 0 = q := congrArg Prod.fst (congrFun matchAll (⟨0, by omega⟩ : Fin (T+1)))
  subst q
  rw [unroll] at matchAll
  exact fun t ht i => congrArg (fun a => a.2 i) (congrFun matchAll ⟨t, by omega⟩)

/-- For every positive width and radius, every ring realizing this diary
has at least w + 2(k+1)r sites. The ring may choose any offset, initial
controller state and initial cells. The same witness works beyond the deadline. -/
theorem sharp (hw : 0 < w) (hr : 0 < r) (k : Nat) (late : 2*k+1 ≤ T)
    (pos : 0 < n) (m q : Nat) (z : Fin n → Cell r)
    (matchAll : (experiment r w k).diary (0,launch r k) T =
      (experiment r w k).ringDiary pos m (q,z) T) :
    w + 2*((k+1)*r) ≤ n := by
  have h := unroll_seen _ pos m q z matchAll
  have per := periodic_lift pos m z
  have a := shift_bound hw hr pos per h
  exact echo_bound hw hr per h late (Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right r late) w) a)

/-- All horizons, including date zero. For a positive even deadline, the
last probe returns one step early. At radius zero only the stationary
source is needed. The radius-r inverse is `Odd.inverse`. -/
theorem lower (hw : 0 < w) (r T : Nat)
    (pos : 0 < n) (m q : Nat) (z : Fin n → Cell r)
    (matchAll : (experiment r w ((T-1)/2)).diary (0,launch r ((T-1)/2)) T =
      (experiment r w ((T-1)/2)).ringDiary pos m (q,z) T) :
    w + 2*(((T+1)/2)*r) ≤ n := by
  by_cases hr : 0 < r
  · by_cases ht : T = 0
    · subst T
      have h := unroll_seen _ pos m q z matchAll
      simpa using shift_bound hw hr pos (periodic_lift pos m z) h
    have h := sharp hw hr ((T-1)/2) (T := T) (by omega) pos m q z matchAll
    rwa [show (T+1)/2 = (T-1)/2+1 by omega]
  · have r0 : r = 0 := by omega
    subst r
    have h := unroll_seen _ pos m q z matchAll
    have per := periodic_lift pos m z
    simp only [Nat.mul_zero, Nat.add_zero]
    by_cases small : n < w
    · have origin : launch 0 ((T-1)/2) 0 = liftRing pos m z 0 :=
        h 0 (by omega) ⟨0,hw⟩
      have far : launch 0 ((T-1)/2) n = liftRing pos m z n :=
        h 0 (by omega) ⟨n,small⟩
      have cycle := per 0
      rw [Int.zero_add] at cycle
      rw [cycle, ← origin] at far
      have bad := congrArg Cell.source far
      simp [launch] at bad
      omega
    · omega

end Distinctions.Observer.RallyTwin.Odd
