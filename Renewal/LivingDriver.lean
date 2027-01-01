module

public import LivingCost

@[expose] public section

/-!
# Controller states and the cost of preserving mixed orders

Suppose a controller generates the working order of the vacancy in each
round. Its entire state, including any phase information it uses, is
counted. It receives no outside input. This is a restriction on the
source of the order sequence. The restriction is unnecessary for the
redraw bounds in LivingCost.

Let p be the number of occupied slots, and R the number of changes of
order in p rounds of perfect mixed operation. The least possible number
d of controller states divides p and satisfies d R ≥ 2 p. We construct a
d-state controller. On a prime number of occupied slots, every mixed
solution requires all p states, even if it redraws often.

This counts distinguishable classical states of an isolated generator.
It gives no lower bound on extra controller storage when a neighboring
station, clock or another part of the ring can supply an input.
-/

namespace LivingRing

variable {w : Word} {p d : Nat}

/-- The readout produces the actual sign, rather than just a command
to toggle some additional uncounted bit. -/
structure Driver (A : Type) (w : Word) where
  state : Nat → A
  step : A → A
  read : A → Bool
  evolves : ∀ t, state (t+1) = step (state t)
  output : ∀ t, read (state t) = w t

def fundamental (w : Word) (d : Nat) :=
  0 < d ∧ repeats w d ∧ ∀ q, 0 < q → repeats w q → d ≤ q

theorem fundamental_exists (hp : 0 < p) (r : repeats w p) : ∃ d, fundamental w d := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases h : ∃ k, 0 < k ∧ k < p ∧ repeats w k
    · obtain ⟨k,pos,less,e⟩ := h
      exact ih k less pos e
    exact ⟨p,hp,r,fun q pos e => Nat.le_of_not_lt (fun less => h ⟨q,pos,less,e⟩)⟩

theorem repeat_mult (r : repeats w p) (k : Nat) : repeats w (p*k) := by
  intro t
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,r,ih]

theorem period_remainder (a : repeats w p) (b : repeats w d) :
    repeats w (p % d) := by
  intro t
  have e := repeat_mult b (p/d) (t+p%d)
  rw [Nat.add_assoc,Nat.mod_add_div,a] at e
  exact e.symm

theorem fundamental_divides (u : fundamental w d) (r : repeats w p) : d ∣ p := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  have small := Nat.mod_lt p u.1
  by_cases eq : p%d=0
  · exact eq
  have := u.2.2 _ (by omega : 0 < p%d) (period_remainder r u.2.1)
  omega

theorem fundamental_mixed (m : mixed w) (u : fundamental w d) : 1 < d := by
  have pos := u.1
  by_cases e : d = 1
  · subst d
    obtain ⟨i,j,diff⟩ := m
    exact False.elim (diff ((one_period_uniform u.2.1 i).trans
      (one_period_uniform u.2.1 j).symm))
  omega

variable {A : Type}

theorem same_future (c : Driver A w) {i j : Nat} (e : c.state i = c.state j) (t : Nat) :
    w (i+t) = w (j+t) := by
  have s : c.state (i+t) = c.state (j+t) := by
    induction t with
    | zero => exact e
    | succ t ih => rw [Nat.add_succ,Nat.add_succ,c.evolves,c.evolves,ih]
  rw [← c.output,← c.output,s]

/-- A state recurrence anywhere on the run gives a period starting
at zero, because full service already supplies an independent period. -/
theorem recurrence_period (r : repeats w p) (hp : 0 < p)
    (c : Driver A w) (i k : Nat) (e : c.state i = c.state (i+k)) :
    repeats w k := by
  intro t
  have enough : i ≤ t + p*i := by
    have := Nat.mul_le_mul_right i hp
    rw [Nat.one_mul] at this
    omega
  have x := same_future c e (t+p*i-i)
  rw [Nat.add_sub_of_le enough,show i+k+(t+p*i-i)=t+k+p*i by omega,
    repeat_mult r,repeat_mult r] at x
  exact x.symm

/-- Any d successive controller states are different. This exhibits
d distinguishable states for every realization, including ones with
transient controller states. -/
theorem state_separation (u : fundamental w d) (c : Driver A w)
    (a : Nat) (i j : Fin d) (e : c.state (a+i.val) = c.state (a+j.val)) : i = j := by
  have ordered (x y : Fin d) (lt : x.val < y.val)
      (eq : c.state (a+x.val) = c.state (a+y.val)) : False := by
    have recurrence := recurrence_period u.2.1 u.1 c (a+x.val) (y.val-x.val)
      (by rw [show a+x.val+(y.val-x.val)=a+y.val by omega]; exact eq)
    have := u.2.2 _ (by omega : 0 < y.val-x.val) recurrence
    omega
  apply Fin.ext
  by_cases h : i.val < j.val
  · exact False.elim (ordered i j h e)
  by_cases g : j.val < i.val
  · exact False.elim (ordered j i g e.symm)
  omega

/-- A cyclic controller attaining the state lower bound. -/
def clock_driver (u : fundamental w d) : Driver (Fin d) w where
  state t := ⟨t%d, Nat.mod_lt _ u.1⟩
  step i := ⟨(i.val+1)%d, Nat.mod_lt _ u.1⟩
  read i := w i.val
  evolves t := by apply Fin.ext; simp [Nat.mod_add_mod]
  output t := (periodic_mod u.2.1 t).symm

theorem flips_period (r : repeats w d) (t : Nat) : flips w (t+d) = flips w t := by
  rw [flips,flips,r,show t+d+1=t+1+d by omega,r]

/-- The coefficient 2 comes from having to cross back. The double
count compares d periods of length p to p periods of length d. -/
theorem period_price (m : mixed w) (r : repeats w p) (e : repeats w d) (pos : 0 < d) :
    p * 2 ≤ d * charge (flips w) 0 p := by
  rw [← repeat_charge _ _ (flips_period r) 0, Nat.mul_comm p d,
    repeat_charge _ _ (flips_period e)]
  exact Nat.mul_le_mul_left _ (two_changes e pos m)

variable {n : Nat} {s : Orders}

/-- An exact state count, with a rate bound on repeated redraws. -/
theorem controller_cost (h : Retains n s) (ok : perfect n s) (m : mixed (word s)) :
    ∃ d, 1 < d ∧ d ∣ n+1 ∧ (n+1)*2 ≤ d * charge (redraw s) 0 (n+1) ∧
      Nonempty (Driver (Fin d) (word s)) ∧
      ∀ {B : Type} (c : Driver B (word s)) (a : Nat) (i j : Fin d),
        c.state (a+i.val) = c.state (a+j.val) → i = j := by
  have r := (service_period h).mp ok
  obtain ⟨d,u⟩ := fundamental_exists (by omega : 0<n+1) r
  refine ⟨d,fundamental_mixed m u,fundamental_divides u r,?_,⟨clock_driver u⟩,
    fun c => state_separation u c⟩
  have eq : redraw s = flips (word s) := funext (redraw_on_success h ok)
  rw [eq]
  exact period_price m r u.2.1 u.1

theorem prime_occupancy (h : Retains n s) (ok : perfect n s) (m : mixed (word s))
    (prime : ∀ d, d ∣ n+1 → d = 1 ∨ d = n+1)
    (c : Driver A (word s)) (a : Nat) (i j : Fin (n+1))
    (e : c.state (a+i.val) = c.state (a+j.val)) : i = j := by
  obtain ⟨d,gt,dvd,_,_,inj⟩ := controller_cost h ok m
  have eq := prime d dvd
  have : d = n+1 := by omega
  subst d
  exact inj c a i j e

theorem pulse_fundamental (k : Nat) : fundamental (pulse k) (k+1) := by
  refine ⟨by omega,pulse_repeats k,?_⟩
  intro q pos r
  have e := r 0
  by_cases small : q < k+1
  · simp [pulse,Nat.mod_eq_of_lt small,Nat.ne_of_gt pos] at e
  omega

/-- The complete tradeoff is attainable at every nontrivial divisor
of the occupied length, including every composite ring. -/
theorem spectrum_attained (big : 1 < d) (dvd : d ∣ n+1) :
    ∃ a, Retains n a ∧ perfect n a ∧ mixed (word a) ∧ fundamental (word a) d ∧
      d * charge (redraw a) 0 (n+1) = (n+1)*2 := by
  cases d with
  | zero => omega
  | succ k =>
    obtain ⟨b,factor⟩ := dvd
    have pos : 0 < k := by omega
    have r : repeats (pulse k) (n+1) := by
      rw [factor]
      exact repeat_mult (pulse_repeats k) b
    obtain ⟨a,h,ok,e⟩ := realize_word _ _ r
    refine ⟨a,h,ok,?_,?_,?_⟩
    · rw [e]; exact pulse_mixed pos
    · rw [e]; exact pulse_fundamental k
    · have eq : redraw a = flips (word a) := funext (redraw_on_success h ok)
      rw [eq,e,factor,repeat_charge _ _ (flips_period (pulse_repeats k)),
        pulse_changes pos,Nat.mul_assoc]

end LivingRing
