module

public import FourReadings

@[expose] public section

/-!
# Classifying a single comparison paired with three successive reports

We work with the difference of two possible deliveries. Periods are
those of the original lattice, including its parity constraint.
-/
namespace Mistake.Readings

theorem linear (v w : V) (a : L v) (b : L w) :
    L (sub v w) ∧ turn (sub v w) = sub (turn v) (turn w) := by
  simp [sub,plus,neg,L,turn] at *; omega

theorem run_difference (v w : V) (a : L v) (b : L w) (j : Nat) :
    L (run v j) ∧ L (run w j) ∧ run (sub v w) j = sub (run v j) (run w j) := by
  induction j with
  | zero => exact ⟨a,b,rfl⟩
  | succ j ih =>
    simp only [run,ih.2.2]
    exact ⟨stable _ ih.1,stable _ ih.2.1,(linear _ _ ih.1 ih.2.1).2⟩

def three (n : Int) (v : V) :=
  n ∣ v.a ∧ n ∣ (turn v).a ∧ n ∣ (turn (turn v)).a
def frame (a b c : Int) : V := ⟨a,c,c,2*b-a⟩
def gain (r : V) := r.b+r.d

theorem decompose (v : V) (h : L v) (n : Int) (e : three n v) :
    ∃ w, L w ∧ v = plus (scale n w) (axis (v.b-v.c)) := by
  unfold three at e
  rw [two_turns v h] at e
  obtain ⟨⟨a,p⟩,⟨b,q⟩,⟨c,s⟩⟩ := e
  refine ⟨frame a b c,by simp only [L,frame]; omega,?_⟩
  cases v
  simp [L,turn,frame,axis,plus,scale,Int.mul_sub,Int.mul_left_comm n 2] at *
  omega

theorem contact (r w : V) (n t : Int) :
    dot (plus (scale n w) (axis t)) r = n * dot w r + t * gain r := by
  rw [dot_add]
  simp [dot,scale,axis,gain,Int.mul_add,Int.mul_assoc]

theorem distinguish (v r : V) (n : Int) (hv : L v) (e : three n v)
    (seen : n ∣ dot v r) (good : gain r = 1 ∨ gain r = -1) :
    same n v zero := by
  obtain ⟨w,hw,f⟩ := decompose v hv n e
  have p := seen
  rw [f,contact] at p
  have t : n ∣ v.b-v.c := by
    have q := Int.dvd_sub p (Int.dvd_mul_right n (dot w r))
    rw [show ∀ a b : Int, a+b-a=b from fun _ _ => by omega] at q
    rcases good with a|a <;> simpa [a] using q
  obtain ⟨u,hu⟩ := t
  refine ⟨plus w (axis u),?_,?_⟩
  · simp only [L,plus,axis] at *; omega
  · rw [f,hu]
    simp [sub,plus,neg,zero,axis,scale,Int.mul_add]


def usable (r : V) := decide (gain r = 1 ∨ gain r = -1)
theorem inventory : (roots.filter usable).length = 16 ∧
    roots.all (fun r => decide (gain r = -2 ∨ gain r = 0 ∨ gain r = 2) ||
      usable r) = true := by decide +kernel

theorem missed (r : V) (hr : Root r) (bad : usable r ≠ true)
    (m : Int) (pos : 0 < m) :
    L (axis m) ∧ ¬ same (2*m) (axis m) zero ∧
    (∀ j, 2*m ∣ (run (axis m) j).a) ∧ 2*m ∣ dot (axis m) r := by
  have g := List.all_eq_true.mp inventory.2 r hr
  simp only [Bool.or_eq_true,decide_eq_true_eq] at g
  have fixed : turn (axis m) = axis m := by simp [axis,turn]; omega
  refine ⟨by simp only [axis,L]; omega, ?_,?_,?_⟩
  · rw [ambiguity]
    intro h
    have q := Int.le_of_dvd pos h
    omega
  · intro j
    have f : run (axis m) j = axis m := by
      induction j with
      | zero => rfl
      | succ j ih => rw [run,ih,fixed]
    rw [f]; exact Int.dvd_zero _
  · have b : dot (axis m) r = m * gain r := by simp [dot,axis,gain,Int.mul_add]
    rw [b]
    rcases g.resolve_right bad with e|e|e
    · exact ⟨-1,by rw [e]; omega⟩
    · exact ⟨0,by rw [e]; omega⟩
    · exact ⟨1,by rw [e]; omega⟩

theorem classification (r : V) (hr : Root r) (m : Int) (pos : 0 < m) :
    (∀ v, L v → three (2*m) v → 2*m ∣ dot v r → same (2*m) v zero)
    ↔ usable r = true := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨l,impossible,f,g⟩ := missed r hr bad m pos
    exact impossible (h _ l ⟨f 0,f 1,f 2⟩ g)
  · intro ok v hv f g
    exact distinguish v r (2*m) hv f g (of_decide_eq_true ok)

end Mistake.Readings
