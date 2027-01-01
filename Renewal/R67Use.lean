module

public import R67Continuation

@[expose] public section
namespace R67

/-- Permanent edge changes have one common black input. -/
def incidence (b l r : Bool) : Bool × Bool := (b ^^ l, b ^^ r)
def parity (a : Bool × Bool) := a.1 ^^ a.2
def push (t a : Bool × Bool) := (t.1 ^^ a.1, t.2 ^^ a.2)

theorem local_effect (b l r : Bool) (a : Bool × Bool) :
    parity (push (incidence b l r) a) = (l ^^ r ^^ parity a) := by
  obtain ⟨x,y⟩ := a
  cases b <;> cases l <;> cases r <;> cases x <;> cases y <;> rfl

def evenOdd (side b c x : Bool) : (Bool × Bool) × (Bool × Bool) :=
  if side then (incidence b x false, incidence c false x)
  else (incidence b false x, incidence c x false)

theorem acts_and_checks (side b c x : Bool) (job flag : Bool × Bool) :
    parity (push (evenOdd side b c x).1 job) = (x ^^ parity job) ∧
    parity (push (evenOdd side b c x).2 flag) = (x ^^ parity flag) := by
  cases side <;> simp [evenOdd, local_effect]

theorem pair_back (t a : Bool × Bool) : push t (push t a) = a := by
  obtain ⟨x,y⟩ := t
  simp [push, ← Bool.xor_assoc]

def bank (a : List (Bool × Bool)) : Bool := a.foldr (fun p s => parity p ^^ s) false

theorem one_hit (pre post : List (Bool × Bool)) (a : Bool × Bool)
    (b l r : Bool) :
    bank (pre ++ push (incidence b l r) a :: post) =
    (l ^^ r ^^ bank (pre ++ a :: post)) := by
  induction pre with
  | nil => simp [bank, local_effect, Bool.xor_assoc]
  | cons hd tl ih =>
    change (parity hd ^^ bank (tl ++ push (incidence b l r) a :: post)) =
      (l ^^ r ^^ (parity hd ^^ bank (tl ++ a :: post)))
    rw [ih]
    generalize bank (tl ++ a :: post) = z
    generalize parity hd = k
    cases k <;> cases z <;> cases l <;> cases r <;> rfl

def swap2 (a : Bool × Bool) : Bool × Bool := (a.2,a.1)
def first2 (a : Bool × Bool) : Bool × Bool := (!a.1,a.2)
theorem corner_reflections (a : Bool × Bool) :
    swap2 (swap2 a) = a ∧ first2 (first2 a) = a ∧
    swap2 (first2 (swap2 (first2 a))) = push (true,true) a ∧
    push (true,true) a ≠ a := by
  obtain ⟨x,y⟩ := a
  cases x <;> cases y <;> decide

theorem repeated_use {X E : Type} (d : X → E → Bool) (x : X)
    (xs : List X) (m : E → Bool) (u v : E) (signal : Bool)
    (hu : (d x u ^^ d (xs.getLastD x) u) = signal)
    (hv : (d x v ^^ d (xs.getLastD x) v) = signal) :
    let y := follow (fun _ => Bool.not) d x xs m
    y u = (signal ^^ m u) ∧ y v = (signal ^^ m v) := by
  rw [history_parity _ (by intro e b; cases b <;> rfl)]
  dsimp [edit]
  rw [hu,hv]
  cases signal <;> simp [gated]

def stripe (n : Nat) : Int := if n % 2 = 0 then 1 else -1
theorem stripe_cancel (n : Nat) : stripe n + stripe (n+1) = 0 := by
  unfold stripe
  split <;> split <;> omega

/-- Norm bound in units of one residual, with the analytic step explicit. -/
theorem accumulate {V : Type} (ok : Nat → V → V → Prop)
    (u v : Nat → V) (start : ok 0 (u 0) (v 0))
    (step : ∀ j n, ok n (u j) (v j) → ok (n+1) (u (j+1)) (v (j+1)))
    (j : Nat) : ok j (u j) (v j) := by
  induction j with
  | zero => exact start
  | succ k h => exact step k k h

theorem scaling_budget (C m : Nat) :
    (2*m*C)*m = 2*C*(m*m) ∧ (m*m)*(m*m) = m^4 := by
  constructor
  · ac_rfl
  · simp only [show 4 = 2+2 by rfl, Nat.pow_add, Nat.pow_two]
end R67
