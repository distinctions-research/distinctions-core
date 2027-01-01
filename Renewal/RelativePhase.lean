module

public import Std

@[expose] public section

/-!
# Relative orientation from modular observations of two currents

Suppose every paired call has 2P - F = ΔD. One probe adds 2P - F
and the other adds 2P + F, modulo M. Reversing the F convention
exchanges the probes. Reversing both currents leaves the zero tests
unchanged. A return with P = -1 winds the second probe by -4, and
a physical return with P = -2 winds it by -8.

For an odd modulus and either return, the complete invariant of the
lifted path graph is the first phase less the endpoint stock D. Thus
the two sign conventions impose different constraints even though no
fixed modulus distinguishes every path from its reverse. This result
concerns reachability. It needs no stochastic model. It does not give
convergence rates or implement a coherent Fourier measurement.
-/

namespace RelativePhase

variable {V : Type}

structure Source (V : Type) where
  D : V → Int
  call : V → V → Int → Int → Prop
  paired : ∀ {x y p f}, call x y p f → call y x (-p) (-f)
  law : ∀ {x y p f}, call x y p f → D y - D x = 2*p - f

inductive Path (g : Source V) : V → V → Int → Int → Prop
  | stay (x) : Path g x x 0 0
  | jump {x y p f} (e : g.call x y p f) : Path g x y p f
  | join {x y z p f r s} (left : Path g x y p f) (right : Path g y z r s) :
      Path g x z (p+r) (f+s)

variable {g : Source V} {x y z : V} {p f r s m : Int}

theorem path_stock (a : Path g x y p f) : g.D y - g.D x = 2*p - f := by
  induction a with
  | stay => omega
  | jump h => exact g.law h
  | join _ _ ih it => omega

theorem invert_phase_path (a : Path g x y p f) : Path g y x (-p) (-f) := by
  induction a with
  | stay x => simpa using Path.stay (g := g) x
  | jump h => exact Path.jump (g.paired h)
  | @join x y z p f r s _ _ ih it =>
    rw [show -(p+r)= -r + -p by omega,show -(f+s)= -s + -f by omega]
    exact Path.join it ih

theorem repeat_return (a : Path g x x p f) (k : Int) : Path g x x (p*k) (f*k) := by
  have copies (i : Nat) : Path g x x (p*(i:Int)) (f*(i:Int)) := by
    induction i with
    | zero => simpa using Path.stay (g := g) x
    | succ i ih =>
      rw [Int.natCast_succ,Int.mul_add,Int.mul_add,Int.mul_one,Int.mul_one]
      exact Path.join ih a
  by_cases h : 0 ≤ k
  · simpa [Int.toNat_of_nonneg h] using copies k.toNat
  · have k' : 0 ≤ -k := by omega
    simpa [Int.toNat_of_nonneg k',Int.mul_neg] using invert_phase_path (copies (-k).toNat)

/-- Visiting the loop and retracing the approach cancels both outside
contributions, regardless of the route to the loop. -/
theorem transplant (a : Path g x y p f) (b : Path g y y r s) :
    Path g x x r s := by
  have h := Path.join (Path.join a b) (invert_phase_path a)
  rwa [show p+r + -p=r by omega,show f+s + -f=s by omega] at h

/-- Integer representatives of a cyclic register. Equal residues give
the same state. Under positive m each reading belongs to [0,m). -/
def tick (m phase delta : Int) := (phase+delta)%m

theorem tick_finite (hm : 0 < m) (a d : Int) : 0 ≤ tick m a d ∧ tick m a d < m :=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hm⟩

theorem tick_join (m a b c : Int) : tick m (tick m a b) c = tick m a (b+c) := by
  unfold tick
  rw [Int.emod_add_emod,Int.add_assoc]

def locked (p f : Int) := 2*p - f
def winding (p f : Int) := 2*p + f

theorem residues (a : Path g x y p f) :
    locked p f = g.D y - g.D x ∧ winding p f = 4*p - (g.D y - g.D x) := by
  have e := path_stock a
  unfold locked winding
  omega

/-- The observed pair of phase readings for zero initial phases. -/
def observe (m p f : Int) : Int × Int := (locked p f % m,winding p f % m)

theorem swap_convention (m p f : Int) : observe m p (-f) = (observe m p f).swap := by
  simp [observe,locked,winding,Int.sub_neg,Int.sub_eq_add_neg]

theorem return_reading (a : Path g x x p f) (m : Int) :
    observe m p f = (0,(4*p)%m) := by
  obtain ⟨u,v⟩ := residues a
  simp [observe,u,v]

/-- One circuit distinguishes the two conventions exactly when the
modulus fails to divide its winding. -/
theorem distinguish_conventions (a : Path g x x p f) (m : Int) :
    observe m p f ≠ observe m p (-f) ↔ ¬ m ∣ 4*p := by
  rw [swap_convention,return_reading a,Int.dvd_iff_emod_eq_zero]
  simp [eq_comm]

theorem reverse_zero (m p f : Int) :
    (locked (-p) (-f) % m = 0 ↔ locked p f % m = 0) ∧
    (winding (-p) (-f) % m = 0 ↔ winding p f % m = 0) := by
  have e : locked (-p) (-f) = -locked p f := by unfold locked; omega
  have h : winding (-p) (-f) = -winding p f := by unfold winding; omega
  simp only [e,h,← Int.dvd_iff_emod_eq_zero,Int.dvd_neg,and_self]

/-- Every fixed modulus misses an entire nonzero circuit and its
reverse after enough repeats. The final source state agrees too. -/
theorem absolute_alias (a : Path g x x p f) (nonzero : p ≠ 0) (hm : 0 < m) :
    ∃ P F, P ≠ 0 ∧ Path g x x P F ∧ Path g x x (-P) (-F) ∧
      observe m P F = (0,0) ∧ observe m (-P) (-F) = (0,0) := by
  have b := repeat_return a m
  have rev := invert_phase_path b
  have w : m ∣ 4*(p*m) := ⟨4*p,by ac_rfl⟩
  have z : m ∣ 4*(-(p*m)) := by rw [Int.mul_neg]; exact Int.dvd_neg.mpr w
  refine ⟨_,_,Int.mul_ne_zero nonzero (by omega),b,rev,?_,?_⟩
  · rw [return_reading b,Int.dvd_iff_emod_eq_zero.mp w]
  · rw [return_reading rev,Int.dvd_iff_emod_eq_zero.mp z]

/-- An odd modulus is supplied by writing m = 2k+1. This definition
also works for generators other than the two named returns. -/
def Generates (m step : Int) := ∀ t : Int, ∃ k : Int, (step*k)%m = t%m

theorem two_generates {k : Int} (odd : m = 2*k+1) : Generates m 2 := by
  intro t
  refine ⟨(k+1)*t,?_⟩
  rw [← Int.mul_assoc,show 2*(k+1)=1+m by omega,
    Int.add_mul,Int.one_mul,Int.add_mul_emod_self_left]

theorem generates_product {a b : Int} (u : Generates m a) (v : Generates m b) :
    Generates m (a*b) := by
  intro t
  obtain ⟨i,hi⟩ := u t
  obtain ⟨j,hj⟩ := v i
  refine ⟨j,?_⟩
  rw [Int.mul_assoc,Int.mul_emod,hj,← Int.mul_emod,hi]

theorem negative_generates {a : Int} (u : Generates m a) : Generates m (-a) := by
  intro t
  obtain ⟨i,hi⟩ := u t
  exact ⟨-i,by rw [Int.neg_mul_neg,hi]⟩

theorem both_returns_generate {k : Int} (odd : m = 2*k+1) :
    Generates m (4*(-1)) ∧ Generates m (4*(-2)) := by
  have two := two_generates odd
  have four := generates_product two two
  exact ⟨negative_generates four,negative_generates (generates_product four two)⟩

/-- A single connected source, with one return at one anchor point.
The projected and physical examples have p = -1 and p = -2. -/
structure Mobile (g : Source V) (m : Int) : Prop where
  connected : ∀ x y, ∃ p f, Path g x y p f
  circuit : ∃ x p f, Path g x x p f ∧ Generates m (4*p)

theorem arbitrary_winding (h : Mobile g m) (x y : V) (target : Int) :
    ∃ p f, Path g x y p f ∧ winding p f % m = target % m := by
  obtain ⟨z,r,s,loopAt,gen⟩ := h.circuit
  obtain ⟨u,v,toLoop⟩ := h.connected x z
  obtain ⟨p,f,travel⟩ := h.connected x y
  obtain ⟨k,hk⟩ := gen (target-winding p f)
  have lap := repeat_return (transplant toLoop loopAt) k
  have lapScore : winding (r*k) (s*k) = (4*r)*k := by
    rw [(residues lap).2,Int.sub_self,Int.sub_zero,Int.mul_assoc]
  refine ⟨_,_,Path.join lap travel,?_⟩
  rw [show winding (r*k+p) (s*k+f) = winding (r*k) (s*k) + winding p f by
      unfold winding; omega,
    lapScore,Int.add_emod,hk,← Int.add_emod,Int.sub_add_cancel]

/-- Two cyclic registers and the current source vertex. Integer phase
representatives are used only through their residues. -/
def reaches (g : Source V) (m : Int) (x : V) (a b : Int) (y : V) (c d : Int) :=
  ∃ p f, Path g x y p f ∧ tick m a (locked p f) = c%m ∧
    tick m b (winding p f) = d%m

theorem phase_classes (h : Mobile g m) (x y : V) (a b c d : Int) :
    reaches g m x a b y c d ↔ (a-g.D x)%m = (c-g.D y)%m := by
  have translate : (a + (g.D y - g.D x))%m = c%m ↔ (a-g.D x)%m = (c-g.D y)%m := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show a+(g.D y-g.D x)-c=a-g.D x-(c-g.D y) by omega]
  constructor
  · rintro ⟨p,f,path,first,_⟩
    rw [tick,(residues path).1] at first
    exact translate.mp first
  · intro same
    obtain ⟨p,f,path,phase⟩ := arbitrary_winding h x y (d-b)
    refine ⟨p,f,path,?_,?_⟩
    · rw [tick,(residues path).1]
      exact translate.mpr same
    · rw [tick,Int.add_emod,phase,← Int.add_emod,show b+(d-b)=d by omega]

/-- A test of the terminal vertex and both phases is constant on
every lifted path exactly when it depends only on locked phase minus
stock. This is a support characterization, independent of rates. -/
theorem all_invariants {B : Type} (h : Mobile g m) (anchor : V)
    (test : V → Int → Int → B) :
    (∀ x a b y c d, reaches g m x a b y c d → test x a b = test y c d) ↔
    ∃ out : Int → B, ∀ x a b, test x a b = out ((a-g.D x)%m) := by
  constructor
  · intro inv
    refine ⟨fun r => test anchor (r+g.D anchor) 0,?_⟩
    intro x a b
    apply inv
    rw [phase_classes h,Int.add_sub_cancel,Int.emod_emod]
  · rintro ⟨out,rule⟩ x a b y c d reach
    rw [rule,rule,(phase_classes h _ _ _ _ _ _).mp reach]

/-- Append a whole number of blocks of m circuits. Both readings
and the endpoint are exactly the same as before. -/
theorem append_alias (a : Path g x y p f) (loopAt : Path g y y r s) (m k : Int) :
    Path g x y (p+r*(m*k)) (f+s*(m*k)) ∧
    observe m (p+r*(m*k)) (f+s*(m*k)) = observe m p f := by
  have b := Path.join a (repeat_return loopAt (m*k))
  refine ⟨b,?_⟩
  obtain ⟨l₁,w₁⟩ := residues a
  obtain ⟨l₂,w₂⟩ := residues b
  have eq : 4*(p+r*(m*k)) - (g.D y-g.D x) =
      4*p - (g.D y-g.D x) + m*(4*r*k) := by
    rw [Int.mul_add,show 4*(r*(m*k))=m*(4*r*k) by ac_rfl]
    omega
  rw [observe,observe,l₁,l₂,w₁,w₂,eq,Int.add_mul_emod_self_left]

/-- The ambiguity is present at every attainable observation, even
after supplying the initial and final states. Both histories can be
forced to have arbitrarily large net counts of opposite signs. No
common duration, common number of calls or equal prior is imposed. -/
theorem sign_unbounded (a : Path g x y p f) (route : Path g y z r s)
    {u v : Int} (loopAt : Path g z z u v) (negative : u < 0) (hm : 0 < m)
    (bound : Int) :
    (∃ P F, Path g x y P F ∧ observe m P F = observe m p f ∧ bound < P) ∧
    (∃ P F, Path g x y P F ∧ observe m P F = observe m p f ∧ P < -bound) := by
  let k : Int := (p.natAbs : Int) + (bound.natAbs : Int) + 1
  have pos : 0 ≤ k := by unfold k; omega
  have big : k ≤ m*k := by
    have e := Int.mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) pos
    rwa [Int.one_mul] at e
  have lt : u*(m*k) ≤ -(m*k) := by
    have e := Int.mul_le_mul_of_nonneg_right (show u ≤ -1 by omega) (by omega : 0 ≤ m*k)
    rwa [Int.neg_mul,Int.one_mul] at e
  have circuit := transplant route loopAt
  obtain ⟨forward,one⟩ := append_alias a circuit m k
  obtain ⟨backward,two⟩ := append_alias a (invert_phase_path circuit) m k
  refine ⟨⟨_,_,backward,two,?_⟩,⟨_,_,forward,one,?_⟩⟩
  · rw [Int.neg_mul]; unfold k at *; omega
  · unfold k at *; omega

/-- Operational version of invariance. The measurement is a function
of residues, with the same value before and after each elementary call. -/
def Stable {B : Type} (g : Source V) (m : Int) (test : V → Int → Int → B) :=
  ∀ {x y p f}, g.call x y p f → ∀ a b,
    test x (a%m) (b%m) = test y (tick m a (locked p f)) (tick m b (winding p f))

theorem stable_path {B : Type} {test : V → Int → Int → B} (inv : Stable g m test)
    (h : Path g x y p f) (a b : Int) :
    test x (a%m) (b%m) = test y (tick m a (locked p f)) (tick m b (winding p f)) := by
  induction h generalizing a b with
  | stay => simp [tick,locked,winding]
  | jump e => exact inv e a b
  | @join x y z p f r s _ _ ih it =>
    have tail := it (tick m a (locked p f)) (tick m b (winding p f))
    have id (c k : Int) : tick m c k % m = tick m c k := Int.emod_emod _ _
    rw [id,id,tick_join,tick_join] at tail
    rw [show locked (p+r) (f+s) = locked p f + locked r s by unfold locked; omega,
      show winding (p+r) (f+s) = winding p f + winding r s by unfold winding; omega]
    exact (ih a b).trans tail

theorem stable_classification {B : Type} (h : Mobile g m) (anchor : V)
    (test : V → Int → Int → B) :
    Stable g m test ↔ ∃ out : Int → B, ∀ x a b,
      test x (a%m) (b%m) = out ((a-g.D x)%m) := by
  rw [← all_invariants h anchor (fun x a b => test x (a%m) (b%m))]
  constructor
  · rintro inv x a b y c d ⟨p,f,path,one,two⟩
    have e := stable_path inv path a b
    rwa [one,two] at e
  · intro inv x y p f e a b
    have w : reaches g m x a b y (a+locked p f) (b+winding p f) :=
      ⟨_,_,Path.jump e,rfl,rfl⟩
    exact inv _ _ _ _ _ _ w

/-- A closed-path decoder. The return interpretation must be supplied.
Both zero and both nonzero are reported as inconclusive. -/
def relative (m p f : Int) : Option Bool :=
  if locked p f % m = 0 then
    if winding p f % m = 0 then none else some false
  else if winding p f % m = 0 then some true else none

def present (flipped : Bool) (f : Int) := if flipped then -f else f

theorem relative_reversal (m p f : Int) :
    relative m (-p) (-f) = relative m p f := by
  simp only [relative,(reverse_zero m p f).1,(reverse_zero m p f).2]

theorem generated_nonzero {step : Int} (gen : Generates m step) (hm : 1 < m) :
    step % m ≠ 0 := by
  obtain ⟨k,e⟩ := gen 1
  intro h
  rw [Int.mul_emod,h,Int.zero_mul,Int.zero_emod,
    Int.emod_eq_of_lt (by decide : (0:Int) ≤ 1) hm] at e
  omega

/-- A single known return classifies the collision convention with
either sign of traversal. No knowledge of the traversal sign enters
the decoder. Its inputs are just the zero flags of the two registers. -/
theorem decode_return (a : Path g x x p f) (gen : Generates m (4*p))
    (hm : 1 < m) (flipped : Bool) :
    relative m p (present flipped f) = some flipped ∧
    relative m (-p) (present flipped (-f)) = some flipped := by
  have low : locked p f % m = 0 := by rw [(residues a).1,Int.sub_self,Int.zero_emod]
  have high : winding p f % m ≠ 0 := by
    rw [(residues a).2,Int.sub_self,Int.sub_zero]
    exact generated_nonzero gen hm
  have other : locked p (-f) = winding p f := by unfold locked winding; omega
  have second : winding p (-f) = locked p f := by unfold locked winding; omega
  have e : relative m p (present flipped f) = some flipped := by
    cases flipped <;> simp [present,relative,low,high,other,second]
  have neg : present flipped (-f) = -present flipped f := by cases flipped <;> rfl
  exact ⟨e,by rw [neg,relative_reversal,e]⟩

/-- Both the projected 15-call score and full 30-call score work.
Their existence in the chosen state space is an explicit premise. -/
theorem named_circuits (a : Path g x x p f) (choice : p = -1 ∨ p = -2)
    {k : Int} (odd : m = 2*k+1) (hm : 1 < m) (flipped : Bool) :
    relative m p (present flipped f) = some flipped ∧
    relative m (-p) (present flipped (-f)) = some flipped := by
  apply decode_return a _ hm
  rcases choice with rfl|rfl
  · exact (both_returns_generate odd).1
  · exact (both_returns_generate odd).2

end RelativePhase
