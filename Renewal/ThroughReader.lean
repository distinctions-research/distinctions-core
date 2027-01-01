module

public import Std

@[expose] public section

/-!
# A finite reader that leaves the outgoing stream law intact

At height i < H, a plus moves the device to i+1 and exits as minus.
A minus at i+1 performs the inverse. Outward offers at the two ends
are fixed. The law never uses the unknown input bias. Occupation
weights are unnormalized. For every word, including rejected offers,
the full product weight is conserved. No stationarity is needed for
the bounded transient ledger or the coupling by a run of plus inputs.
-/

namespace ThroughReader

def gate (h : Nat) (x : Nat × Bool) : Nat × Bool :=
  match x with
  | (i,true) => if i < h then (i+1,false) else (i,true)
  | (i,false) => if i = 0 then (i,false) else (i-1,true)

theorem valid (h i : Nat) (b : Bool) (ok : i ≤ h) : (gate h (i,b)).1 ≤ h := by
  cases b <;> simp only [gate] <;> split <;> simp <;> omega

theorem inverse (h i : Nat) (b : Bool) (ok : i ≤ h) :
    gate h (gate h (i,b)) = (i,b) := by
  cases b with
  | false =>
    cases i with
    | zero => simp [gate]
    | succ j => simp [gate,show j < h by omega]
  | true =>
    by_cases e : i < h <;> simp [gate,e]

def weight (a b : Nat) (u : Bool) := if u then a else b
def state (a b h i : Nat) := a^i * b^(h-i)
def word (a b : Nat) (xs : List Bool) := (xs.map (weight a b)).foldr (· * ·) 1

theorem adjacent (a b h i : Nat) (e : i < h) :
    state a b h i * a = state a b h (i+1) * b := by
  unfold state
  rw [show h-i=h-(i+1)+1 by omega,Nat.pow_succ,Nat.pow_succ]
  ac_rfl

theorem local_mass (a b h i : Nat) (u : Bool) (ok : i ≤ h) :
    state a b h i * weight a b u =
    state a b h (gate h (i,u)).1 * weight a b (gate h (i,u)).2 := by
  cases u with
  | false =>
    cases i with
    | zero => rfl
    | succ j =>
      simpa [gate,weight] using (adjacent a b h j (by omega)).symm
  | true =>
    by_cases e : i < h
    · simpa [gate,e,weight] using adjacent a b h i e
    · simp [gate,e]

/-- Departure list is kept in reverse order for immediate inversion. -/
def run (h i : Nat) : List Bool → Nat × List Bool
  | [] => (i,[])
  | x::xs =>
    let r := gate h (i,x)
    let s := run h r.1 xs
    (s.1,s.2 ++ [r.2])

theorem bounded (h i : Nat) (xs : List Bool) (ok : i ≤ h) : (run h i xs).1 ≤ h := by
  induction xs generalizing i with
  | nil => exact ok
  | cons x xs ih => exact ih _ (valid h i x ok)

theorem last (h i : Nat) (xs : List Bool) (x : Bool) :
    run h i (xs ++ [x]) =
      ((gate h ((run h i xs).1,x)).1,(gate h ((run h i xs).1,x)).2 :: (run h i xs).2) := by
  induction xs generalizing i with
  | nil => rfl
  | cons u us ih => simp only [List.cons_append,run,ih]

theorem invert (h i : Nat) (xs : List Bool) (ok : i ≤ h) :
    run h (run h i xs).1 (run h i xs).2 = (i,xs) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [run,last,ih _ (valid h i x ok),inverse h i x ok]

theorem word_last (a b : Nat) (xs : List Bool) (x : Bool) :
    word a b (xs ++ [x]) = word a b xs * weight a b x := by
  induction xs with
  | nil => simp [word]
  | cons u us ih =>
    simp only [word,List.cons_append,List.map_cons,List.foldr_cons] at ih ⊢
    rw [ih,Nat.mul_assoc]

theorem transparent (a b h i : Nat) (xs : List Bool) (ok : i ≤ h) :
    state a b h i * word a b xs =
    state a b h (run h i xs).1 * word a b (run h i xs).2 := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have e : word a b (x::xs) = weight a b x * word a b xs := rfl
    rw [e,← Nat.mul_assoc,local_mass a b h i x ok]
    simp only [run,word_last]
    rw [Nat.mul_right_comm,ih _ (valid h i x ok),Nat.mul_assoc]

theorem run_length (h i : Nat) (xs : List Bool) :
    (run h i xs).2.length = xs.length := by
  induction xs generalizing i <;> simp_all [run]

def hits : List Bool → Nat
  | [] => 0
  | u::us => u.toNat + hits us

theorem hits_snoc (xs : List Bool) (u : Bool) :
    hits (xs ++ [u]) = hits xs + u.toNat := by
  induction xs with
  | nil => simp [hits]
  | cons a xs ih => simp [hits,ih,Nat.add_assoc]

theorem local_stock (h i : Nat) (u : Bool) :
    i + u.toNat = (gate h (i,u)).1 + (gate h (i,u)).2.toNat := by
  cases u <;> simp only [gate] <;> split <;> simp <;> omega

theorem prepare_cost (h i : Nat) (xs : List Bool) :
    i + hits xs = (run h i xs).1 + hits (run h i xs).2 := by
  induction xs generalizing i with
  | nil => rfl
  | cons u us ih =>
    have e := ih (gate h (i,u)).1
    have k := local_stock h i u
    simp only [run,hits,hits_snoc]
    omega

theorem plus_run (h i n : Nat) (ok : i ≤ h) :
    (run h i (List.replicate n true)).1 = min h (i+n) := by
  induction n generalizing i with
  | zero => simp [run,Nat.min_eq_right ok]
  | succ n ih =>
    rw [List.replicate_succ,run]
    have t := ih _ (valid h i true ok)
    dsimp only
    rw [t]
    simp only [gate]
    split <;> simp only <;> omega

theorem synchronizes (h i j : Nat) (a : i ≤ h) (b : j ≤ h) :
    (run h i (List.replicate h true)).1 = (run h j (List.replicate h true)).1 := by
  rw [plus_run h i h a,plus_run h j h b]; omega

/-- A reversible downstream machine receives the full tape in chronological
order. At product-law initialization all input words have the same weights
as the corresponding output words together with the new resident. -/
theorem both_directions (a b h i : Nat) (xs : List Bool) (ok : i ≤ h) :
    let y := run h i xs
    run h y.1 y.2 = (i,xs) ∧ y.2.length = xs.length ∧ y.1 ≤ h ∧
    state a b h i * word a b xs = state a b h y.1 * word a b y.2 ∧
    state b a h i * word b a xs = state b a h y.1 * word b a y.2 :=
  ⟨invert h i xs ok,run_length h i xs,bounded h i xs ok,
    transparent a b h i xs ok,transparent b a h i xs ok⟩

def span (a b h start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => span a b h start n + state a b h (start+n)

theorem blocks (a b h n k : Nat) :
    span a b h 0 (n+k) = span a b h 0 n + span a b h n k := by
  induction k with
  | zero => simp [span]
  | succ k ih => rw [← Nat.add_assoc,span,ih,span,Nat.add_assoc,Nat.zero_add]

def core (a b d : Nat) (i : Nat) := a^i * b^(d-1-i)

theorem lower (a b d n : Nat) (le : n ≤ d) :
    span a b (2*d-1) 0 n = b^d * span a b (d-1) 0 n := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    rw [span,span,ih (by omega),Nat.mul_add]
    congr 1
    simp only [state,Nat.zero_add,show 2*d-1-n=d+(d-1-n) by omega,Nat.pow_add]
    ac_rfl

theorem upper (a b d n : Nat) (le : n ≤ d) :
    span a b (2*d-1) d n = a^d * span a b (d-1) 0 n := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    rw [span,span,ih (by omega),Nat.mul_add]
    congr 1
    simp only [state,Nat.zero_add,show 2*d-1-(d+n)=d-1-n by omega,Nat.pow_add]
    ac_rfl

/-- For 2d states, a majority threshold yields error b^d/(a^d+b^d). -/
theorem error (a b d : Nat) :
    (a^d + b^d) * span a b (2*d-1) 0 d =
       b^d * span a b (2*d-1) 0 (d+d) := by
  rw [blocks,lower _ _ d d (by omega),upper _ _ d d (by omega)]
  rw [Nat.add_mul,Nat.mul_add]
  ac_rfl

theorem eight :
    span 9 1 7 0 8 = 6562*span 9 1 7 0 4 ∧
    span 1 9 7 0 8 = 6562*span 1 9 7 4 4 ∧
    10^9 < 154472*6562 := by decide

end ThroughReader
