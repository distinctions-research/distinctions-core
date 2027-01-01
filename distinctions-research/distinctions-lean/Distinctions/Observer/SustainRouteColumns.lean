module

public import Distinctions.Observer.SustainRoutePulse

@[expose] public section

/-!
# Pairing translated binary schedules

List the translates of one generator on each wire, retaining repeated
terms with XOR multiplicity. Number the X coefficients backwards and
the Z coefficients forwards. For a reciprocal generator the two use
the same bits. A Z strictly before X contributes exactly when the time
gap is a positive multiple of the route period.
-/

namespace Distinctions.Observer.RoutePulse.Columns

abbrev Bits := Nat → Bool

/-- Off the diagonal the two index orders have equal contributions. -/
theorem diagonal (n : Nat) (m : Nat → Nat → Bool)
    (sym : ∀ i j, m i j = m j i) :
    parity n (fun i => parity n (m i)) = parity n (fun i => m i i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity]
    change _ = (parity n (fun i => m i i) ^^ m n n)
    have row : (fun i => parity (n+1) (m i)) =
        (fun i => parity n (m i) ^^ m n i) := by
      funext i
      rw [parity,sym i n]
    rw [row,parity_xor,ih,parity]
    exact (show ∀ x y z : Bool, (x ^^ y ^^ (y ^^ z)) = (x ^^ z) by decide) _ _ _

/-- The given gap puts the X date q−i+a exactly gap tours after the
Z date j+b. Only dates 0 through q of the generator are sampled. -/
def entries (g : Bits) (q a b gap i j : Nat) : Bool :=
  decide (q+a = i+j+b+gap) && (g i && g j)

def pairs (g : Bits) (q a b gap : Nat) : Bool :=
  parity (q+1) (fun i => parity (q+1) (entries g q a b gap i))

def center (g : Bits) (p gap : Nat) : Bool :=
  if gap ≤ p ∧ (p-gap)%2 = 0 then g ((p-gap)/2) else false

theorem pair_count (g : Bits) (q a b gap : Nat) (ha : a ≤ q) (hb : b ≤ q) :
    pairs g q a b gap = center g (q+a-b) gap := by
  have sym (i j : Nat) : entries g q a b gap i j = entries g q a b gap j i := by
    unfold entries
    rw [Nat.add_comm i j,Bool.and_comm (g i)]
  unfold pairs
  rw [diagonal _ _ sym]
  unfold center
  split
  · next h =>
      let t := (q+a-b-gap)/2
      have eq : (fun i => entries g q a b gap i i) = (fun i => decide (t=i) && g i) := by
        funext i
        have same : (q+a = i+i+b+gap) ↔ t = i := by unfold t; omega
        simp only [entries,same,Bool.and_self]
      rw [eq,spike,if_pos (show t < q+1 by unfold t; omega)]
  · next h =>
      have eq : (fun i => entries g q a b gap i i) = (fun _ : Nat => false) := by
        funext i
        simp only [entries,decide_eq_false (show q+a ≠ i+i+b+gap by omega),Bool.false_and]
      rw [eq]
      clear eq
      exact (show ∀ n, parity n (fun _ => false) = false by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [parity,ih,Bool.xor_false]) _

/-- At most N positive multiples of d can fit within the horizon. -/
def interactions (g : Bits) (q N a b d : Nat) :=
  parity N (fun i => pairs g q a b ((i+1)*d))

def column (g : Bits) (N p d : Nat) :=
  parity N (fun i => center g p ((i+1)*d))

theorem reduction (g : Bits) (q N a b d : Nat) (ha : a ≤ q) (hb : b ≤ q) :
    interactions g q N a b d = column g N (q+a-b) d := by
  unfold interactions column
  apply congrArg (parity N)
  funext i
  exact pair_count g q a b _ ha hb

theorem no_later_pair (g : Bits) (q N a b d i : Nat)
    (fit : q+a < (N+1)*d) (hi : N ≤ i) : pairs g q a b ((i+1)*d) = false := by
  have bound : (N+1)*d ≤ (i+1)*d := Nat.mul_le_mul_right d (Nat.succ_le_succ hi)
  have none (x y : Nat) : entries g q a b ((i+1)*d) x y = false := by
    simp only [entries,decide_eq_false (show q+a ≠ x+y+b+(i+1)*d by omega),Bool.false_and]
  have zero (n : Nat) : parity n (fun _ => false) = false := by
    induction n with
    | zero => rfl
    | succ m ih => rw [parity,ih,Bool.xor_false]
  unfold pairs
  simp only [show ∀ x, entries g q a b ((i+1)*d) x = fun _ => false from fun x => funext (none x),zero]

def sum : List Nat → (Nat → Bool) → Bool
  | [], _ => false
  | x::xs, f => f x ^^ sum xs f

theorem sum_eq {f h : Bits} (l : List Nat) (same : ∀ i ∈ l, f i = h i) :
    sum l f = sum l h := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [sum,sum,same i (by simp),ih (fun j hj => same j (by simp [hj]))]

def fits (q M : Nat) (xs : List Nat) := ∀ i ∈ xs, q+i < M

/-- Count all translated pairs and allow a constant exchange at the end. -/
def decision (g : Bits) (q N : Nat) (x z : List Nat) (pol : Bool) (d : Nat) :=
  pol ^^ sum x (fun a => sum z (fun b => interactions g q N a b d))

theorem expansion (g : Bits) (q M N : Nat) (x z : List Nat) (pol : Bool) (d : Nat)
    (size : M ≤ 2*q+1) (hx : fits q M x) (hz : fits q M z) :
    decision g q N x z pol d =
      (pol ^^ sum x (fun a => sum z (fun b => column g N (q+a-b) d))) := by
  unfold decision
  apply congrArg (Bool.xor pol)
  apply sum_eq
  intro a ha
  apply sum_eq
  intro b hb
  have := hx a ha
  have := hz b hb
  exact reduction _ _ _ _ _ _ (by omega) (by omega)

/-- Any sum of allowed nonnegative lags uses just one copy on X. -/
theorem synthesize (g : Bits) (q M N : Nat) (z : List Nat) (pol : Bool) (d : Nat)
    (len : q < M) (size : M ≤ 2*q+1) (hz : fits q M z) :
    decision g q N [0] z pol d = (pol ^^ sum z (fun b => column g N (q-b) d)) := by
  rw [expansion g q M N [0] z pol d size (by intro i hi; simp at hi; omega) hz]
  simp only [sum,Nat.add_zero,Bool.xor_false]

end Distinctions.Observer.RoutePulse.Columns
