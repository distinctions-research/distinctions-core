module

public import SharedRepair
public import SharedDate

@[expose] public section

/-!
# A clock trial computed from the actual four-bit repair

A cell owns the even display and its odd neighbor to the right.
Reports are the parities of the left and right display differences.
Step labels are used only by the proof, never by the repair.
-/
namespace SharedStreams
open DateCheck

structure Line where
  u : Int → W
  y : Int → W

def A (v : Line) (i : Int) := Repair.d (p (v.y (i-1))) (p (v.u i))
def B (v : Line) (i : Int) := Repair.d (p (v.u i)) (p (v.y i))
def Z (v : Line) (i : Int) := Repair.d (p (v.y (i-1))) (p (v.y i))

def even (v : Line) : Line :=
  ⟨fun i => repair (v.y (i-1)) (v.u i) (v.y i),v.y⟩
def odd (v : Line) : Line :=
  ⟨v.u,fun i => repair (v.u i) (v.y i) (v.u (i+1))⟩

def tick (v : Line) := odd (even v)
def back (v : Line) := even (odd v)

theorem undo_e (v : Line) : even (even v) = v := by
  simp only [even,DateCheck.reverse]

theorem undo_o (v : Line) : odd (odd v) = v := by
  simp only [odd,DateCheck.reverse]

theorem inverse (v : Line) : tick (back v) = v ∧ back (tick v) = v := by
  simp only [tick,back,undo_e,undo_o,and_self]

theorem projection (l m r : W) :
    p (repair l m r) = Repair.gate (p l) (p m) (p r) := by
  rw [shift,Repair.gate,Repair.d,Bool.xor_assoc,Bool.xor_left_comm]

theorem exchange (l m r : W) :
    (Repair.d (p l) (p (repair l m r)),Repair.d (p (repair l m r)) (p r)) =
      (Repair.d (p m) (p r), Repair.d (p l) (p m)) := by
  rw [projection,Repair.transport]

theorem first (v : Line) (i : Int) : A (even v) i = B v i ∧ B (even v) i = A v i :=
  Prod.mk.inj (exchange (v.y (i-1)) (v.u i) (v.y i))

theorem second (v : Line) (i : Int) : B (odd v) i = A v (i+1) ∧ A (odd v) (i+1) = B v i := by
  simp only [A,B,odd,Int.add_sub_cancel]
  exact Prod.mk.inj (exchange (v.u i) (v.y i) (v.u (i+1)))

theorem second' (v : Line) (i : Int) : A (odd v) i = B v (i-1) := by
  simpa only [Int.sub_add_cancel] using (second v (i-1)).2

theorem streams (v : Line) (i : Int) :
    A (tick v) i = A v (i-1) ∧ B (tick v) i = B v (i+1) := by
  rw [tick,second',(first _ _).2,(second _ _).1,(first _ _).1]
  exact ⟨rfl,rfl⟩

theorem returning (v : Line) (i : Int) :
    A (back v) i = A v (i+1) ∧ B (back v) i = B v (i-1) := by
  rw [back,(first _ _).1,(first _ _).2,(second _ _).1,second']
  exact ⟨rfl,rfl⟩


inductive At (v : Line) : Int → Line → Prop where
  | start : At v 0 v
  | next {t w} : At v t w → At v (t+1) (tick w)
  | prev {t w} : At v t w → At v (t-1) (back w)

theorem travel {v w : Line} {t : Int} (h : At v t w) (i : Int) :
    A w i = A v (i-t) ∧ B w i = B v (i+t) := by
  induction h generalizing i with
  | start => simp
  | @next s z _ ih =>
    rw [(streams _ _).1,(streams _ _).2,(ih _).1,(ih _).2,
        show i-1-s=i-(s+1) by omega,show i+1+s=i+(s+1) by omega]
    exact ⟨rfl,rfl⟩
  | @prev s z _ ih =>
    rw [(returning _ _).1,(returning _ _).2,(ih _).1,(ih _).2,
        show i+1-s=i-(s-1) by omega,show i-1+s=i+(s-1) by omega]
    exact ⟨rfl,rfl⟩

def trial (w : Line) (q i : Int) := xor (A w (i+q)) (B w (i-q))

theorem paired (v : Line) (i : Int) : B v i = xor (A v i) (Z v i) := by
  simp only [A,B,Z,Repair.d]
  generalize p (v.u i) = a
  generalize p (v.y i) = b
  generalize p (v.y (i-1)) = c
  cases a <;> cases b <;> cases c <;> decide

theorem trial_law {v w : Line} {t : Int} (h : At v t w) (q i : Int) :
    trial w q i =
      xor (xor (A v (i+(q-t))) (A v (i-(q-t)))) (Z v (i-(q-t))) := by
  rw [trial,(travel h _).1,(travel h _).2,paired,
    show i+q-t=i+(q-t) by omega,show i-q+t=i-(q-t) by omega,Bool.xor_assoc]

theorem true_date {v w : Line} {t : Int} (h : At v t w) : trial w t = Z v := by
  funext i
  simp [trial_law h]

/-- On a closed ring a half-circumference misdating gives the true
word with a shifted origin. A reader insensitive to origin must tie. -/
theorem alias {v w : Line} {t : Int} (h : At v t w) (d : Int)
    (period : ∀ i, A v (i+2*d) = A v i) :
    trial w (t+d) = fun i => trial w t (i-d) := by
  funext i
  rw [trial_law h,true_date h,show t+d-t=d by omega,
    show i+d=i-d+2*d by omega,period]
  simp

theorem score_tie {S : Type} {v w : Line} {t : Int}
    (h : At v t w) (d : Int) (period : ∀ i, A v (i+2*d) = A v i)
    (score : (Int → Bool) → S)
    (invariant : ∀ a, score (fun i => a (i-d)) = score a) :
    score (trial w (t+d)) = score (trial w t) := by
  rw [alias h d period,invariant]

end SharedStreams
