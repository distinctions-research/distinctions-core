module

public import MistakeRoots

@[expose] public section

/-!
# Two comparisons and the same report read before and after sharing

On the even-sum lattice the four integer outputs have an integer
inverse. This also answers the finite question, including even periods.
-/
namespace Mistake.Readings

def L (v : V) := (v.a+v.b+v.c+v.d)%2=0
def scale (n : Int) (v : V) : V := ⟨n*v.a,n*v.b,n*v.c,n*v.d⟩
def sub (v w : V) := plus v (neg w)
def same (n : Int) (v w : V) := ∃ u, L u ∧ sub v w = scale n u
def matchOutputs (n : Int) (v w : V) := ∃ u, sub v w = scale n u

def turn (v : V) : V :=
  ⟨(v.a+v.c-(v.b-v.d))/2,(v.b+v.d+(v.a-v.c))/2,
    (v.a+v.c+(v.b-v.d))/2,(v.b+v.d-(v.a-v.c))/2⟩

def read (v : V) : V := ⟨v.a, dot v c, dot v y, (turn v).a⟩
def restore (w : V) : V :=
  let last := 2*w.d-w.a+w.b
  ⟨w.a,last+w.c+w.b,last+w.c,last⟩

theorem lattice (w : V) : L (restore w) := by
  simp only [L,restore]; omega

theorem recover (v : V) (h : L v) : restore (read v) = v := by
  cases v
  simp [restore,read,dot,c,y,turn,L] at *
  omega

theorem realize (w : V) : read (restore w) = w := by
  cases w
  simp [restore,read,dot,c,y,turn]
  omega

theorem difference (v w : V) :
    sub (restore v) (restore w) = restore (sub v w) := by
  simp [sub,plus,neg,restore,V.mk.injEq]; omega

theorem hom (n : Int) (v : V) : scale n (restore v) = restore (scale n v) := by
  simp only [scale,restore,Int.mul_add,Int.mul_sub,Int.mul_left_comm n 2]

theorem mod_recover (n : Int) (v w : V) (a : L v) (b : L w) :
    matchOutputs n (read v) (read w) ↔ same n v w := by
  have e : sub v w = restore (sub (read v) (read w)) := by
    rw [← difference,recover v a,recover w b]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨restore t,lattice t,by rw [e,h,hom]⟩
  · rintro ⟨t,ht,h⟩
    refine ⟨read t,?_⟩
    rw [e,← recover t ht,hom] at h
    simpa only [realize] using congrArg read h


theorem stable (v : V) (h : L v) : L (turn v) := by
  simp only [L,turn] at *; omega

theorem two_turns (v : V) (h : L v) : turn (turn v) = ⟨v.c,v.d,v.a,v.b⟩ := by
  simp only [turn,L,V.mk.injEq] at *; omega

def axis (t : Int) : V := ⟨0,t,0,t⟩
theorem along (v : V) (t : Int) : turn (plus v (axis t)) = plus (turn v) (axis t) := by
  simp [axis,turn,plus]; omega

def run (v : V) : Nat → V
  | 0 => v
  | n+1 => turn (run v n)

theorem all_times (v : V) (t : Int) (n : Nat) :
    run (plus v (axis t)) n = plus (run v n) (axis t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih,along,run]

theorem blind (v : V) (t : Int) (n : Nat) :
    (run (plus v (axis t)) n).a = (run v n).a := by
  rw [all_times]; simp [plus,axis]

theorem ambiguity (n t : Int) : same n (axis t) zero ↔ n ∣ t := by
  constructor
  · rintro ⟨w,_,e⟩
    exact ⟨w.b,by simpa [sub,plus,neg,zero,scale,axis] using congrArg V.b e⟩
  · rintro ⟨u,rfl⟩
    exact ⟨axis u,by simp only [L,axis]; omega,by simp [sub,plus,neg,zero,scale,axis]⟩

end Mistake.Readings
