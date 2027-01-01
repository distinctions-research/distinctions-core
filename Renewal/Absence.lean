module

public import Std

@[expose] public section

/- Recursion XLIX. Discrete consequences of the manuscript's matrix
   reductions. Nonnegative units throughout the balances can be scaled.
   The reductions, analytic limits and optimality proofs are in the text. -/
namespace Absence

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem sum_scaled (c n : Nat) (f : Nat → Nat) :
    total (fun k => c * f k) n = c * total f n := by
  induction n with
  | zero => simp [total]
  | succ n h => simp only [total,h,Nat.mul_add]

theorem fixed_balance (b p : Nat → Nat) (c : Nat)
    (step : ∀ i, b (i+1) + c * p i = b i) (n : Nat) :
    b n + c * total p n = b 0 := by
  induction n with
  | zero => simp [total]
  | succ n h =>
    have t := step n
    simp only [total,Nat.mul_add]
    omega

theorem fixed_bound (b p : Nat → Nat) (c : Nat)
    (step : ∀ i, b (i+1) + c * p i = b i) (n : Nat) :
    c * total p n ≤ b 0 := by
  have := fixed_balance b p c step n
  omega

theorem moving_bound (b p s : Nat → Nat) (c : Nat)
    (step : ∀ i, b (i+1) + c * p i ≤ b i + s i) (n : Nat) :
    b n + c * total p n ≤ b 0 + total s n := by
  induction n with
  | zero => simp [total]
  | succ n h =>
    have t := step n
    simp only [total,Nat.mul_add]
    omega

theorem straight_branch (mass mass' q q' a p : Nat)
    (loss : mass' + p = mass) (gain : q' = q + a*p)
    (ok : q' ≤ mass') :
    mass' - q' + (1+a)*p = mass - q := by
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem quiet_residual (d b p s : Nat)
    (h : d*b = (d+1)*p + s) : (d+1)*p ≤ d*b := by omega

theorem quiet_geometric (d k a b : Nat) (h : (d+k)*b=(d-k)*a) :
    (d+k)*b ≤ (d+k)*a := by
  rw [h]
  exact Nat.mul_le_mul_right a (by omega)

theorem coverage (m d r : Nat) (copies : 1 ≤ r)
    (cells : d*r ≤ m) : d ≤ m := by
  have h := Nat.mul_le_mul_left d copies
  rw [Nat.mul_one] at h
  omega

theorem count_threshold (m d h : Nat) (budget : m ≤ d) :
    m*d*h*d ≤ d*d*h*d :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ budget))

theorem menu_weight (n w totalWeight : Nat)
    (mass : totalWeight ≤ (n+1)*w) :
    totalWeight-w ≤ n*w := by
  rw [Nat.add_mul,Nat.one_mul] at mass
  omega

theorem menu_strict (n w rest : Nat) (h : rest ≤ n*w) (t : 0 < w) :
    rest < (n+1)*w := by
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem two_readouts : (29+24)^2 + (24+17)^2 =
    ((29-24)^2 + (24-17)^2) + 2*2208 := by decide

theorem exact_gap : 40*2208*2679821 = 29440*1167*6889 := by decide
theorem gap_bounds : 1098*2679821 < 100000*29440 ∧
    100000*29440 < 1099*2679821 := by decide

/- Pauli action on a signed Bloch triple. -/
def A (v : Int × Int × Int) := (v.2.1, -v.1, v.2.2)
def B (v : Int × Int × Int) := (v.1, -v.2.1, -v.2.2)
theorem orderAAB (x y z : Int) : B (A (A (x,y,z))) = (-x,y,-z) := by
  simp [A,B]
theorem orderABA (x y z : Int) : A (B (A (x,y,z))) = (x,-y,-z) := by
  simp [A,B]
theorem order_visible (x y z : Int) (hx : x ≠ 0) :
    (B (A (A (x,y,z)))).1 ≠ (A (B (A (x,y,z)))).1 := by
  rw [orderAAB,orderABA]
  simp
  omega
end Absence

/- Sign quotient, finite coefficients and incidence counts.
   Dynamics, the trace reduction and uniform bounds are in the text. -/
namespace Vacancy

def links (a : Bool) : List Bool → List Bool
  | [] => []
  | x :: xs => Bool.xor a x :: links x xs

def rebuild (a : Bool) : List Bool → List Bool
  | [] => []
  | x :: xs => Bool.xor a x :: rebuild (Bool.xor a x) xs

theorem invert (a x : Bool) : Bool.xor a (Bool.xor a x) = x := by
  cases a <;> cases x <;> rfl

theorem rebuild_links (a : Bool) (xs : List Bool) : rebuild a (links a xs) = xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [links, rebuild, invert, ih]

theorem links_rebuild (a : Bool) (xs : List Bool) : links a (rebuild a xs) = xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [links, rebuild, invert, ih]

theorem both_flipped (a x : Bool) : Bool.xor (!a) (!x) = Bool.xor a x := by
  cases a <;> cases x <;> rfl

theorem global_flip (a : Bool) (xs : List Bool) :
    links (!a) (xs.map Bool.not) = links a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.map, links, both_flipped, ih]

theorem sign_class (a b : Bool) (xs ys : List Bool) :
    links a xs = links b ys ↔ (b = a ∧ ys = xs) ∨ (b = (!a) ∧ ys = xs.map Bool.not) := by
  constructor
  · intro h
    have e : b = a ∨ b = (!a) := by cases a <;> cases b <;> decide
    rcases e with h' | h'
    · subst b
      left
      exact ⟨rfl, by rw [← rebuild_links a ys, ← h, rebuild_links]⟩
    · subst b
      right
      exact ⟨rfl, by rw [← rebuild_links (!a) ys, ← h, ← global_flip a xs, rebuild_links]⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact (global_flip a xs).symm

def sign (b : Bool) : Int := if b then -1 else 1

-- The number of walks from the hub to itself and one leaf of each pair.
def wave (s t : Int) : Nat → Int × Int × Int
  | 0 => (1,0,0)
  | n+1 =>
    let (h,x,y) := wave s t n
    (2*x+2*y, h+s*x, h+t*y)

def moment (a b : Bool) (n : Nat) := (wave (sign a) (sign b) n).1

-- The sixth derivative of the squared survival amplitude at zero.
def sixth (a b : Bool) :=
  let f := moment a b
  (-2)*f 0*f 6 + 12*f 1*f 5 - 30*f 2*f 4 + 20*f 3*f 3

theorem early (a b : Bool) :
    moment a b 1 = 0 ∧ moment a b 2 = 4 ∧ moment a b 4 = 20 := by
  cases a <;> cases b <;> decide

theorem sixth_value (a b : Bool) :
    sixth a b = -2456 + 144 * sign a * sign b := by
  cases a <;> cases b <;> decide

theorem bow_contrast :
    (sixth false false - sixth true false) * 5 = 2 * 720 := by decide

-- The eighth derivative on the chain, leaving backtrack count B free.
def eighth (a b : Bool) (B : Int) :=
  70*(sign a+sign b)^2-112*(B+sign a*sign b)

theorem chain_contrast (a b : Bool) (B : Int) :
    eighth a b B = 140 - 112*B + 28*sign a*sign b := by
  cases a <;> cases b <;> simp [eighth, sign] <;> omega

theorem six_contacts (a b c d e f : Nat)
    (hu : a+c ≥ 2) (hv : b+c ≥ 2) (h : a+b ≥ 2)
    (hx : d+f ≥ 2) (hy : e+f ≥ 2) (k : d+e ≥ 2) :
    a+b+c+d+e+f ≥ 6 := by omega

theorem equality_contacts (a b c d e f extra : Nat)
    (hu : a+c ≥ 2) (hv : b+c ≥ 2) (h : a+b ≥ 2)
    (hx : d+f ≥ 2) (hy : e+f ≥ 2) (k : d+e ≥ 2)
    (s : a+b+c+d+e+f+extra ≤ 6) :
    a=1 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1 ∧ f=1 ∧ extra=0 := by omega

-- The mean of S over its four spin states, doubled, is one.
-- Thus 2S - I has values 1 and -3 in multiplicities three and one.
def centered (a : Bool) := 2 * sign a - 1
def sumCenter (f : Bool → Int) := 3 * centered false * f false + centered true * f true

theorem centered_zero : sumCenter (fun _ => 1) = 0 := by decide

theorem centered_sixth :
    sumCenter (fun a => sumCenter (fun b => sixth a b)) * 80 = 9 * 720 * 64 := by decide

theorem paired_trials (ff fg gf gg : Int) :
    (ff+gg)-(fg+gf) = ff-fg-gf+gg := by omega

end Vacancy

/- Local proofs for the moving-distinction chapter. Marks are indexed by
   resident and candidate slots, so the move exchanges their track names.
   When the addresses coincide, the second mark is a dummy left unchanged.
   Jobs may have any type. No stochastic convergence claim is formalized. -/
namespace EvolvingChannels

structure Cell (A : Type) where
  resident : Bool
  sense : Bool
  here : Bool
  there : Bool
  first : A
  second : A

variable {A : Type}

def collision (distinct : Bool) (s : Cell A) : Cell A :=
  if s.resident == s.here then
    ⟨s.here ^^ s.sense, s.sense, s.here ^^ s.sense, s.there, s.second, s.first⟩
  else if distinct then
    ⟨s.there ^^ (!s.sense), !s.sense, s.there ^^ s.sense,
     s.here ^^ (!s.sense), s.first, s.second⟩
  else
    ⟨s.here ^^ s.sense, s.sense, s.here ^^ (!s.sense), s.there, s.first, s.second⟩

def chosen (distinct : Bool) (s : Cell A) : Bool :=
  if distinct && (s.resident != s.here) then s.there else s.here

theorem collision_twice (d : Bool) (s : Cell A) :
    collision d (collision d s) = s := by
  rcases s with ⟨m,c,x,y,a,b⟩
  cases d <;> cases m <;> cases c <;> cases x <;> cases y <;> rfl

theorem predicted_mark (d : Bool) (s : Cell A) :
    (collision d s).resident = (chosen d s ^^ (collision d s).sense) := by
  rcases s with ⟨m,c,x,y,a,b⟩
  cases d <;> cases m <;> cases c <;> cases x <;> cases y <;> rfl

/-- In the extremal single-mark rule there is no sense register.
    Jobs are swapped on a match. The output marks are once again in address order.
    Slot labels themselves are exchanged on each distinct refusal. -/
def oneMark {J : Type} (d : Bool) (s : Bool × Bool × Bool × J × J) :
    Bool × Bool × Bool × J × J :=
  let (m,x,y,a,b) := s
  if m == x then (m,x,y,b,a)
  else if d then (!y,y,x,a,b)
  else (x,m,y,a,b)

theorem single_twice (d : Bool) (s : Bool × Bool × Bool × A × A) :
    oneMark d (oneMark d s) = s := by
  rcases s with ⟨m,x,y,a,b⟩
  cases d <;> cases m <;> cases x <;> cases y <;> rfl

end EvolvingChannels

/- Finite indices of the cyclic swap example. These statements check the
   reachability and address obstructions after the matrix reduction. -/
namespace CyclicCrossing

def reflect (i k : Fin 3) : Fin 3 :=
  ⟨(2 * i.val + 3 - k.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem single_reflection :
    (∀ k : Fin 3, k = 2 ∨ k = reflect 0 2 ∨ k = reflect 1 2) ∧
    (∀ j k : Fin 3, k = reflect 0 j ∨ k = reflect 1 j ∨ k = reflect 2 j) := by
  decide +kernel

theorem reflection_involutive :
    ∀ i k : Fin 3, reflect i (reflect i k) = k := by
  decide +kernel

def reachable (k j : Fin 3) : Prop :=
    (j = 0 ∧ k = 0) ∨ (j = 1 ∧ (k = 1 ∨ k = 2)) ∨ j = 2

theorem short_horizon :
    ∀ k j : Fin 3, ((j = 0 ∧ k = 0) ∨ (j = 1 ∧ (k = 1 ∨ k = 2))) → j ≠ 2 := by
  decide +kernel

theorem two_hits_force_all_addresses :
    ∀ i : Fin 3, (i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 ∧
        reachable (i+1) (i+1) ∧ reachable (i+2) (i+2)) := by
  unfold reachable
  decide +kernel

/-- For each measurement outcome j, killing two distinct qubit lines
    makes its effect zero. The sum of the effects cannot then be identity. -/
theorem no_removal (killed : Fin 3 → Fin 3 → Prop)
    (must_kill : ∀ k j, reachable k j → killed k j)
    (span : ∀ j k l, k ≠ l → killed k j → killed l j → ∀ m, killed m j)
    (complete : ∀ k, ∃ j, ¬ killed k j) : False := by
  obtain ⟨j,h⟩ := complete 0
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with h0 | h1 | h2
  · subst j; exact h (must_kill 0 0 (by unfold reachable; decide))
  · subst j
    exact h (span 1 1 2 (by decide)
      (must_kill 1 1 (by unfold reachable; decide))
      (must_kill 2 1 (by unfold reachable; decide)) 0)
  · subst j; exact h (must_kill 0 2 (by unfold reachable; decide))

/-- Integer numerators of the trine overlaps squared, denominator four. -/
def wt (k j : Fin 3) : Nat := if k = j then 4 else 1

theorem exclusion_and_repreparation : ∀ k : Fin 3,
    (4 - wt k k = 0) ∧
    ((4 - wt k 0) + (4 - wt k 1) + (4 - wt k 2) = 6) ∧
    (4 * (wt k 0 ^ 2 + wt k 1 ^ 2 + wt k 2 ^ 2) = 3 * 24) := by
  decide +kernel


end CyclicCrossing
