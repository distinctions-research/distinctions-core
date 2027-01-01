module

public import CollisionAmplify

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# An echo from a three-site basis seed

Two copies of (stationary mark, east, west) at every site on a finite
ring. Each copy runs the XOR step. After motion, each site applies
the same Hadamard to 111|000 and 000|111, fixing all other inputs.
This conserves one eastbound and one westbound occupation in the
prepared sector. The first encounter splits the colors. On the second
encounter that same gate recombines them.

The common positions and uncolored marks represent the occupied
rail in either trajectory. The two integer coefficients use a shared
denominator sqrt(2)^scale. The word and trigger lemmas justify this
representation only on the stated sector. Site indices are naturals
less than n, with marks extended by zero. The law receives n only
through the cyclic successor and predecessor.
-/

namespace Collision.Echo
open Amplify Wave Readout

structure Pattern where
  e : Nat
  w : Nat
  m : Nat → Bool

def succ (n i : Nat) := if i+1 = n then 0 else i+1
def pred (n i : Nat) := if i = 0 then n-1 else i-1

def move (n : Nat) (a : Pattern) : Pattern :=
  ⟨succ n a.e, pred n a.w, fun i => a.m i ^^ decide (a.e=i) ^^ decide (a.w=i)⟩

/-- At a site the two moving bits must both be present along with a mark. -/
def hit (a : Pattern) := decide (a.e = a.w) && a.m a.e

def shape (n t : Nat) : Pattern :=
  ⟨if t = n then 0 else t, if t = 0 then 0 else n-t,
    fun i => decide (i = 0 ∨ (0<i ∧ i<n ∧
        ((i<t ∧ t ≤ n-i) ∨ (n-i<t ∧ t ≤ i))))⟩

def seed (n : Nat) : Pattern :=
  ⟨n-1,1,fun i => decide (i = 0 ∨ i = 1 ∨ i = n-1)⟩

theorem parity (a b : Bool) : (a ^^ b) = true ↔ ¬(a = true ↔ b = true) := by
  cases a <;> cases b <;> simp

theorem first (n : Nat) (hn : 3 ≤ n) : move n (seed n) = shape n 0 := by
  have eq : n-1+1 = n := by omega
  simp only [move,seed,shape,succ,pred,eq,ite_true,ite_eq_right (show 1 ≠ 0 by omega),
    ite_eq_right (show 0 ≠ n by omega), Pattern.mk.injEq, true_and]
  funext i
  rw [Bool.eq_iff_iff]
  simp only [parity,decide_eq_true_iff]
  omega

theorem motion (n t : Nat) (ht : t < n) :
    move n (shape n t) = shape n (t+1) := by
  have a : succ n (shape n t).e = (shape n (t+1)).e := by
    simp [succ,shape,show t ≠ n by omega]
  have b : pred n (shape n t).w = (shape n (t+1)).w := by
    simp [pred,shape]
    split
    · omega
    · split <;> omega
  have c : (move n (shape n t)).m = (shape n (t+1)).m := by
    funext i
    rw [Bool.eq_iff_iff]
    simp only [move,shape,parity,decide_eq_true_iff,ite_eq_right (show t ≠ n by omega)]
    split <;> omega
  unfold move
  rw [a,b]
  exact congrArg (fun m => Pattern.mk _ _ m) c

theorem close (n : Nat) (hn : 3 ≤ n) : shape n n = shape n 0 := by
  simp [shape,show 0 ≠ n by omega,show n ≠ 0 by omega]
  funext i
  rw [Bool.eq_iff_iff]
  simp
  omega

theorem meet (n t : Nat) (ht : t ≤ n) :
    hit (shape n t) = true ↔ t = 0 ∨ t = n := by
  by_cases h : t = 0
  · subst t
    simp [hit,shape]
  by_cases k : t = n
  · subst t
    simp [hit,shape]
  simp [hit,shape,h,k]
  omega

abbrev Wire := Nat × Bool × Track

def word (a : Pattern) (b : Bool) : Wire → Bool
  | (i,r,.mark) => (r == b) && a.m i
  | (i,r,.east) => (r == b) && decide (a.e=i)
  | (i,r,.west) => (r == b) && decide (a.w=i)

def localPair (a : Pattern) (b : Bool) (i : Nat) : Prop :=
    (∀ g, word a b (i,b,g) = true) ∧
    (∀ g, word a b (i,!b,g) = false)

theorem control (a : Pattern) (b : Bool) (i : Nat) :
    localPair a b i ↔ hit a = true ∧ i = a.e := by
  constructor
  · intro h
    have e := h.1 .east
    have w := h.1 .west
    have m := h.1 .mark
    simp [word] at e w m
    simp [hit,e,w,m]
  · intro h
    obtain ⟨yes,rfl⟩ := h
    simp [hit] at yes
    constructor <;> intro g <;> cases g <;> simp [word,← yes.1,yes.2]

theorem outside (n : Nat) (hn : 3 ≤ n) (b r : Bool) (g : Track) (i : Nat) (hi : i ≠ 0) :
    word (shape n 0) b (i,r,g) = false := by
  cases g <;> simp [shape,word,hi,Ne.symm hi,show 0 ≠ n by omega]

theorem full (d i : Nat) (hi : i < 2*d+1) :
    (shape (2*d+1) (d+1)).m i = true := by
  simp [shape]
  omega

theorem all_read (d i : Nat) (hi : i < 2*d+1) :
    let a := shape (2*d+1) (d+1)
    word a false (i,false,.mark) ≠ word a true (i,false,.mark) := by
  simp [word,full d i hi]

/-- At peak spread even a joint detector missing just one site loses the sign. -/
theorem missing_site (d : Nat) (A : Nat → Prop) (i : Nat) (hi : i < 2*d+1) (miss : ¬ A i) :
    let a := shape (2*d+1) (d+1)
    let W := fun u : Wire => A u.1
    doubled W (word a false) (word a true) .plus =
      doubled W (word a false) (word a true) .minus := by
  exact (untouched_record (i := (i,false,.mark)) miss (all_read d i hi)).1

/-- Each rail has zero of the frozen bond parities from the first
construction. This does not exclude different conserved quantities. -/
def bond (n : Nat) (a : Pattern) (i : Nat) : Bool :=
    a.m i ^^ a.m (succ n i) ^^ decide (a.e = succ n i) ^^ decide (a.w = i)

theorem uniform (n t i : Nat) (hn : 3 ≤ n) (ht : t ≤ n) (hi : i < n) :
    bond n (shape n t) i = false := by
  suffices ¬ bond n (shape n t) i = true by
    cases h : bond n (shape n t) i <;> simp_all
  simp only [bond,shape,succ,parity,decide_eq_true_iff]
  by_cases endp : i+1 = n
  · simp only [ite_eq_left endp]
    split <;> split <;> simp only [true_or, iff_true] <;> omega
  · simp only [ite_eq_right endp]
    split <;> split <;> omega

structure State where
  form : Pattern
  coeff : Pair
  scale : Nat

def tick (n : Nat) (x : State) : State :=
  let a := move n x.form
  if hit a then ⟨a,mix x.coeff,x.scale+1⟩ else ⟨a,x.coeff,x.scale⟩

def run (n : Nat) : Nat → State → State
  | 0, x => x
  | t+1, x => tick n (run n t x)

def color (s : Bool) : Pair := if s then (0,1) else (1,0)
def initial (n : Nat) (s : Bool) : State := ⟨seed n, color s, 0⟩

theorem split_color (s : Bool) : mix (color s) = input s := by cases s <;> rfl

theorem prepare (n : Nat) (hn : 3 ≤ n) (s : Bool) :
    run n 1 (initial n s) = ⟨shape n 0,input s,1⟩ := by
  have hit0 := (meet n 0 (by omega)).mpr (.inl rfl)
  simp [run,initial,tick,first n hn,hit0,split_color]

theorem lap (n t : Nat) (hn : 3 ≤ n) (s : Bool) (lt : t < n) :
    run n (t+1) (initial n s) = ⟨shape n t,input s,1⟩ := by
  induction t with
  | zero => exact prepare n hn s
  | succ t ih =>
    have away : ¬ hit (shape n (t+1)) = true := by
      rw [meet n (t+1) (by omega)]
      omega
    rw [run,ih (by omega)]
    simp only [tick,motion n t (by omega),ite_eq_right away]

theorem readback (n : Nat) (hn : 3 ≤ n) (s : Bool) :
    run n (n+1) (initial n s) = ⟨shape n 0,result s,2⟩ := by
  have last := lap n (n-1) hn s (by omega)
  have eq : n-1+1 = n := by omega
  rw [eq] at last
  have hit0 := (meet n 0 (by omega)).mpr (.inl rfl)
  rw [run,last]
  simp only [tick,motion n (n-1) (by omega),eq,close n hn,ite_eq_left hit0,decode]

theorem peak (d : Nat) (hd : 0 < d) (s : Bool) :
    let a := run (2*d+1) (d+2) (initial (2*d+1) s)
    a.coeff = input s ∧ a.scale = 1 ∧
    (∀ i, i < 2*d+1 → a.form.m i = true) := by
  rw [lap (2*d+1) (d+1) (by omega) s (by omega)]
  exact ⟨rfl,rfl,full d⟩

/-- On an even ring the travelers also pass through the antipode.
That cell has no mark. The 111 block is therefore inactive there. -/
theorem antipode (d : Nat) (hd : 0 < d) :
    let a := shape (2*d) d
    a.e = d ∧ a.w = d ∧ a.m d = false ∧ hit a = false := by
  simp [hit,shape,show d ≠ 2*d by omega,show d ≠ 0 by omega,
    show 2*d-d = d by omega]

/-- Every site distinguishes the rails. A traveling occupation suffices
even where there is no stationary mark. -/
theorem coverage (n i : Nat) (_hn : 3 ≤ n) (hi : i < n) :
    let a := shape n ((n+1)/2)
    ∃ g : Track, word a false (i,false,g) ≠ word a true (i,false,g) := by
  by_cases k : (n+1)/2 = i
  · exact ⟨.east, by simp [word,shape,show (n+1)/2 ≠ n by omega,k] <;> omega⟩
  · exact ⟨.mark, by simp [word,shape]; omega⟩

theorem hidden (n : Nat) (hn : 3 ≤ n) (s : Bool) (A : Nat → Prop)
    (i : Nat) (hi : i < n) (miss : ¬ A i) :
    let a := run n ((n+1)/2+1) (initial n s)
    let W := fun u : Wire => A u.1
    a.coeff = input s ∧ a.scale = 1 ∧
    doubled W (word a.form false) (word a.form true) .plus =
      doubled W (word a.form false) (word a.form true) .minus := by
  rw [lap _ _ hn s (by omega)]
  obtain ⟨g,h⟩ := coverage n i hn hi
  exact ⟨rfl,rfl,(untouched_record (i := (i,false,g)) miss h).1⟩

theorem last_shape (n : Nat) (hn : 3 ≤ n) : shape n (n-1) = seed n := by
  simp [shape,seed,show n-1 ≠ n by omega,show n-1 ≠ 0 by omega,show n-(n-1) = 1 by omega]
  funext i
  rw [Bool.eq_iff_iff]
  simp
  omega

theorem coast (n t : Nat) (s : Bool) (lt : t < n) :
    run n t ⟨shape n 0,result s,2⟩ = ⟨shape n t,result s,2⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have away : ¬ hit (shape n (t+1)) = true := by
      rw [meet n (t+1) (by omega)]
      omega
    rw [run,ih (by omega)]
    simp only [tick,motion n t (by omega),ite_eq_right away]

theorem add_time (n a b : Nat) (x : State) : run n (a+b) x = run n b (run n a x) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc,run,ih]; rfl

/-- Same basis word and same color. The numerator and denominator have
both doubled after the two Hadamards. No minimal period is asserted. -/
theorem returns (n : Nat) (hn : 3 ≤ n) (s : Bool) :
    run n (2*n) (initial n s) = ⟨seed n, (2*(color s).1,2*(color s).2),2⟩ := by
  rw [show 2*n = (n+1)+(n-1) by omega,add_time,readback n hn,
    coast n (n-1) s (by omega),last_shape n hn]
  cases s <;> rfl

/-- If an untouched qubit copied the occupied rail during the lap,
the two spectator columns must be mixed separately. Here four times
the output probabilities are sums of squared numerators. -/
def marginal (u v : Pair) : Pair :=
  (u.1*u.1 + v.1*v.1, u.2*u.2 + v.2*v.2)

theorem spectator (s : Bool) :
    let p := input s
    marginal (mix (p.1,0)) (mix (0,p.2)) = (2,2) := by
  cases s <;> rfl

theorem undisturbed (s : Bool) :
    let p := input s
    marginal (mix p) (0,0) = if s then (0,4) else (4,0) := by
  cases s <;> rfl

end Collision.Echo
