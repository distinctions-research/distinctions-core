module

public import Std

@[expose] public section

/-!
# A binary processor carrying current must be a single cycle

A socket records a resident state and an incoming bit. An involution
pairs it with the new state and outgoing bit. Apply the same rule to
that pair to undo the step. Given stationary traffic, both the paired
socket and the other socket at the same state reverse its imbalance.

The finite list need only cover the resident states. A self-loop using
two distinct sockets and a two-state cycle with parallel channels are
allowed. A fixed socket forces zero current throughout its component.
-/

namespace PortCycle
variable {V : Type}
abbrev Socket (V : Type) := V × Bool

structure Processor (V : Type) where
  gate : Socket V → Socket V
  undo : ∀ a, gate (gate a) = a
  states : List V
  covers : ∀ x, x ∈ states

variable (p : Processor V)

inductive Reach (x : V) : V → Prop where
  | here : Reach x x
  | call {y} (path : Reach x y) (b : Bool) : Reach x (p.gate (y,b)).1

def Connected := ∀ x y, Reach p x y

structure Flow where
  j : Socket V → Int
  opposite : ∀ a, j (p.gate a) = -j a
  balanced : ∀ x, j (x,true) + j (x,false) = 0

/-- Net oriented flux from nonnegative socket traffic. The only
stationarity equation used is conservation at each resident. -/
def fromTraffic (w : Socket V → Nat)
    (steady : ∀ x, w (x,true) + w (x,false) =
      w (p.gate (x,true)) + w (p.gate (x,false))) : Flow p where
  j a := (w a : Int) - w (p.gate a)
  opposite a := by rw [p.undo]; omega
  balanced x := by have h := steady x; omega

variable {p} (f : Flow p)

theorem other_socket (x : V) (b : Bool) : f.j (x,!b) = -f.j (x,b) := by
  have := f.balanced x
  cases b <;> simp only [Bool.not_false,Bool.not_true] <;> omega

theorem local_magnitude (x : V) (a b : Bool) :
    (f.j (x,a)).natAbs = (f.j (x,b)).natAbs := by
  have := f.balanced x
  cases a <;> cases b <;> omega

theorem path_magnitude {x y : V} (r : Reach p x y) (a b : Bool) :
    (f.j (x,a)).natAbs = (f.j (y,b)).natAbs := by
  induction r generalizing b with
  | here => exact local_magnitude f x a b
  | @call y path c ih =>
    refine (ih c).trans ?_
    rw [local_magnitude f _ b (p.gate (y,c)).2]
    change _ = (f.j (p.gate (y,c))).natAbs
    rw [f.opposite]
    omega

theorem global_magnitude (conn : Connected p) (a b : Socket V) :
    (f.j a).natAbs = (f.j b).natAbs := path_magnitude f (conn a.1 b.1) a.2 b.2

theorem endpoint_stops (conn : Connected p) (a : Socket V) (fixed : p.gate a = a) :
    ∀ b, f.j b = 0 := by
  intro b
  have h := f.opposite a
  rw [fixed] at h
  have := global_magnitude f conn a b
  omega

def Active := ∃ a, f.j a ≠ 0

theorem all_live (conn : Connected p) (run : Active f) (a : Socket V) :
    f.j a ≠ 0 ∧ p.gate a ≠ a := by
  obtain ⟨b,k⟩ := run
  have := global_magnitude f conn a b
  exact ⟨by omega,fun e => k (endpoint_stops f conn a e b)⟩

def out (x : V) := decide (0 < f.j (x,true))
def succ (x : V) := (p.gate (x,out f x)).1
def pred (x : V) := (p.gate (x,!out f x)).1

theorem positive_iff (conn : Connected p) (run : Active f) (x : V) (b : Bool) : 0 < f.j (x,b) ↔ b = out f x := by
  have := f.balanced x
  have h := (all_live f conn run (x,true)).1
  cases b <;> simp [out] <;> omega

theorem positive_port (conn : Connected p) (run : Active f) (x : V) :
    0 < f.j (x,out f x) := by
  have h := (all_live f conn run (x,true)).1
  have := f.balanced x
  unfold out
  by_cases k : 0 < f.j (x,true)
  · simp [k]
  · simp [k]; omega

theorem forward_gate (conn : Connected p) (run : Active f) (x : V) :
    p.gate (x,out f x) = (succ f x,!out f (succ f x)) := by
  have k := positive_port f conn run x
  have t := f.opposite (x,out f x)
  refine Prod.ext ?_ ?_
  · rfl
  change (p.gate (x,out f x)).2 = !out f (succ f x)
  by_cases h : (p.gate (x,out f x)).2 = out f (succ f x)
  · have g : p.gate (x,out f x) = (succ f x,out f (succ f x)) := by
      refine Prod.ext ?_ h
      rfl
    rw [g] at t
    have := positive_port f conn run (succ f x)
    omega
  · exact Bool.eq_not_of_ne h

theorem backward_gate (conn : Connected p) (run : Active f) (x : V) :
    p.gate (x,!out f x) = (pred f x,out f (pred f x)) := by
  have k := positive_port f conn run x
  have t := f.opposite (x,!out f x)
  rw [other_socket] at t
  refine Prod.ext ?_ ?_
  · rfl
  apply (positive_iff f conn run (pred f x) _).mp
  change 0 < f.j (p.gate (x,!out f x))
  rw [t]
  omega

theorem cycle_inverses (conn : Connected p) (run : Active f) (x : V) :
    pred f (succ f x) = x ∧ succ f (pred f x) = x := by
  constructor
  · unfold pred
    rw [← forward_gate f conn run x,p.undo]
  · unfold succ
    rw [← backward_gate f conn run x,p.undo]

theorem successor_bijective (conn : Connected p) (run : Active f) :
    (∀ x y, succ f x = succ f y → x = y) ∧ (∀ y, ∃ x, succ f x = y) := by
  constructor
  · intro x y e
    have h := congrArg (pred f) e
    rwa [(cycle_inverses f conn run x).1,(cycle_inverses f conn run y).1] at h
  · intro y
    exact ⟨pred f y,(cycle_inverses f conn run y).2⟩

def iterate (g : V → V) (x : V) : Nat → V
  | 0 => x
  | n+1 => g (iterate g x n)

theorem iter_join (g : V → V) (x : V) (m n : Nat) :
    iterate g x (m+n) = iterate g (iterate g x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,iterate,iterate,ih]

theorem iter_shift (g : V → V) (x : V) (n : Nat) :
    iterate g (g x) n = g (iterate g x n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate,ih]

/-- Every point in a finite forward orbit of an injection returns.
The list may even repeat entries. -/
theorem finite_return (g : V → V) (inj : ∀ x y, g x = g y → x = y) (m : Nat)
    (xs : List V) (len : xs.length ≤ m) (x : V)
    (incl : ∀ i, i ≤ m → iterate g x i ∈ xs) :
    ∃ n, n < m ∧ iterate g x (n+1) = x := by
  classical
  induction m generalizing xs x with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)
    exact False.elim (List.not_mem_nil (e ▸ incl 0 (Nat.le_refl _)))
  | succ m ih =>
    by_cases h : ∃ n, n < m+1 ∧ iterate g x (n+1) = x
    · exact h
    have hx : x ∈ xs := incl 0 (by omega)
    have k : (xs.erase x).length ≤ m := by rw [List.length_erase_of_mem hx]; omega
    -- Only the first m iterates are needed in the shorter list.
    have no : ∀ i, i ≤ m → iterate g (g x) i ∈ xs.erase x := by
      intro i hi
      rw [iter_shift]
      have ne : g (iterate g x i) ≠ x := fun e => h ⟨i,by omega,e⟩
      exact (List.mem_erase_of_ne ne).mpr (incl (i+1) (by omega))
    obtain ⟨n,l,b⟩ := ih _ k (g x) no
    rw [iter_shift] at b
    exact ⟨n,by omega,inj _ _ b⟩

theorem return_time (conn : Connected p) (run : Active f) (x : V) :
    ∃ n, n < p.states.length ∧ iterate (succ f) x (n+1) = x :=
  finite_return _ (successor_bijective f conn run).1 _ p.states (Nat.le_refl _) x
    (fun _ _ => p.covers _)

theorem single_cycle (conn : Connected p) (run : Active f) (x y : V) :
    ∃ n, iterate (succ f) x n = y := by
  have r := conn x y
  induction r with
  | here => exact ⟨0,rfl⟩
  | @call z path b ih =>
    obtain ⟨n,h⟩ := ih
    by_cases e : b = out f z
    · subst b
      exact ⟨n+1,by rw [iterate,h]; rfl⟩
    · have k := Bool.eq_not_of_ne e
      rw [k]
      obtain ⟨m,_,q⟩ := return_time f conn run z
      have u := congrArg (pred f) q
      rw [iterate,(cycle_inverses f conn run _).1] at u
      exact ⟨n+m,by rw [iter_join,h,u]; rfl⟩

/-- True carries one unit, false carries none. Charge is the
incoming amount minus the amount emitted. -/
def unit (b : Bool) : Int := if b then 1 else 0
def sign (b : Bool) : Int := if b then 1 else -1
def charge (p : Processor V) (a : Socket V) := unit a.2 - unit (p.gate a).2

theorem reverse_charge (a : Socket V) : charge p (p.gate a) = -charge p a := by
  unfold charge
  rw [p.undo]
  omega

theorem forward_charge (conn : Connected p) (run : Active f) (x : V) :
    2 * charge p (x,out f x) = sign (out f x) + sign (out f (succ f x)) := by
  rw [charge,forward_gate f conn run]
  simp only
  cases out f x <;> cases out f (succ f x) <;> decide

def along (g : V → V) (h : V → Int) (x : V) : Nat → Int
  | 0 => 0
  | n+1 => along g h x n + h (iterate g x n)

theorem accumulated_charge (conn : Connected p) (run : Active f) (x : V) (n : Nat) :
    2 * along (succ f) (fun y => charge p (y,out f y)) x n =
      2 * along (succ f) (fun y => sign (out f y)) x n +
        sign (out f (iterate (succ f) x n)) - sign (out f x) := by
  induction n with
  | zero => simp [along,iterate]
  | succ n ih =>
    rw [along,along,iterate]
    have := forward_charge f conn run (iterate (succ f) x n)
    omega

theorem cycle_charge (conn : Connected p) (run : Active f) (x : V) (n : Nat)
    (back : iterate (succ f) x n = x) :
    along (succ f) (fun y => charge p (y,out f y)) x n =
      along (succ f) (fun y => sign (out f y)) x n := by
  have h := accumulated_charge f conn run x n
  rw [back] at h
  omega

/-- Follow a move, then use the other bit at the state reached.
At a fixed socket this turns the walk around. This rule is defined
even when the current vanishes. -/
def cross (p : Processor V) (a : Socket V) : Socket V :=
  ((p.gate a).1, !(p.gate a).2)
def previous (p : Processor V) (a : Socket V) := p.gate (a.1,!a.2)

theorem cross_inverse (a : Socket V) :
    previous p (cross p a) = a ∧ cross p (previous p a) = a := by
  simp [previous,cross,p.undo]

theorem cross_return (a : Socket V) :
    ∃ n, n < 2 * p.states.length ∧ iterate (cross p) a (n+1) = a := by
  let ports := p.states.map (fun x => (x,false)) ++ p.states.map (fun x => (x,true))
  have all (b : Socket V) : b ∈ ports := by
    rcases b with ⟨x,b⟩
    cases b <;> simp [ports,p.covers]
  have inj : ∀ x y, cross p x = cross p y → x = y := by
    intro x y e
    have h := congrArg (previous p) e
    rwa [(cross_inverse x).1,(cross_inverse y).1] at h
  exact finite_return _ inj _ ports (by simp [ports]; omega) a (fun _ _ => all _)

/-- A single walk, continuing through the opposite bit at every
state, visits every resident in a connected processor. It may return
along the same path if there are fixed sockets. -/
theorem traverse_residents (conn : Connected p) (a : Socket V) (x : V) :
    ∃ n, (iterate (cross p) a n).1 = x := by
  have h := conn a.1 x
  induction h with
  | here => exact ⟨0,rfl⟩
  | @call y path b ih =>
    obtain ⟨n,rfl⟩ := ih
    by_cases e : b = (iterate (cross p) a n).2
    · subst b
      exact ⟨n+1,rfl⟩
    · rw [Bool.eq_not_of_ne e]
      obtain ⟨k,_,back⟩ := cross_return (p := p) (iterate (cross p) a n)
      have prev := congrArg (previous p) back
      rw [iterate,(cross_inverse _).1] at prev
      exact ⟨n+k,by rw [iter_join,prev]; rfl⟩

end PortCycle
