module

public import Std

@[expose] public section

/-!
# The live frontier and the physical root bit

Scope. The first part counts outgoing live links of arbitrary finite strict
folded shapes. The second uses the aligned two-branch sector of the folded
Hamiltonian (see the passing-sector reduction in *When Repairs Agree* and
the current report). It checks the sign algebra, the exact conditional
readout and single-link partial trace, with common scalar factors removed.
It does not prove the Hamiltonian sector reduction, the probability law
of shapes, infinite-volume estimates or the cost of implementing a reader.
-/

namespace LiveAnswer

/-! ## Geometry
Row j of length w contains (j+x,j) for 0 ≤ x < w.
List order is bottom first. Width of a missing row is zero. -/

def width : List Nat → Nat
  | [] => 0
  | w :: _ => w

def strict : List Nat → Prop
  | [] => True
  | w :: s => width s < w ∧ strict s

-- Count tails x in [0,n) with x ≥ t.
def countFrom (n t : Nat) :=
  ((List.range n).filter fun x => decide (t ≤ x)).length

theorem countFrom_eq (n t : Nat) : countFrom n t = n - t := by
  induction n with
  | zero => simp [countFrom]
  | succ n ih =>
    unfold countFrom at *
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : t ≤ n
    · simp [h]; omega
    · simp [h]; omega

-- East head has offset x+1 in the same row. North exists if x>0,
-- with head at offset x−1 in the next row.
theorem east_test (w x : Nat) : w - 1 ≤ x ↔ w ≤ x+1 := by omega
theorem north_test (v x : Nat) : v+1 ≤ x ↔ 0 < x ∧ v ≤ x-1 := by omega

def live : List Nat → Nat
  | [] => 0
  | w :: s => countFrom w (w-1) + countFrom w (width s + 1) + live s

theorem live_eq_width (s : List Nat) (h : strict s) : live s = width s := by
  induction s with
  | nil => rfl
  | cons w s ih =>
    obtain ⟨lt,t⟩ := h
    rw [live,width,countFrom_eq,countFrom_eq,ih t]
    omega

theorem depth_le_width (s : List Nat) (h : strict s) : s.length ≤ width s := by
  induction s with
  | nil => simp [width]
  | cons w s ih =>
    obtain ⟨lt,t⟩ := h
    simp only [List.length_cons,width]
    have := ih t
    omega

-- The proof assumes the output is legal. An attempted jump over a
-- missing row inserts zero lengths, which fails strictness.
def addAt : List Nat → Nat → List Nat
  | [],0 => [1]
  | w::s,0 => (w+1)::s
  | [],j+1 => 0::addAt [] j
  | w::s,j+1 => w::addAt s j

theorem live_step (s : List Nat) (j : Nat)
    (h : strict s) (h' : strict (addAt s j)) :
    live (addAt s j) = live s + if j = 0 then 1 else 0 := by
  rw [live_eq_width _ h', live_eq_width _ h]
  cases j <;> cases s <;> simp [width,addAt]

-- Each row above the bottom contributes all cells except its diagonal.
def above : List Nat → Nat
  | [] => 0
  | w :: s => (w - 1) + above s

def interior (s : List Nat) := above s.tail

theorem above_step (s : List Nat) (j : Nat) :
    above (addAt s j) = above s + if 0 < s[j]?.getD 0 then 1 else 0 := by
  induction j generalizing s with
  | zero =>
    cases s with
    | nil => simp [addAt,above]
    | cons w s => simp [addAt,above]; split <;> omega
  | succ j ih =>
    cases s with
    | nil => simp [addAt,above,ih]
    | cons w s => simp [addAt,above,ih,Nat.add_assoc]

theorem interior_step (s : List Nat) (j : Nat) :
    interior (addAt s j) =
    interior s + if 0 < j ∧ 0 < s[j]?.getD 0 then 1 else 0 := by
  cases j <;> cases s <;> simp [addAt,interior,above_step]

/-! ## The phase and the local swap measurement
False denotes +1, true denotes −1. On fixing a shape and dividing out
the common phase i^m, branch q accumulates q^m. A root bit b assigns
relative sign (−1)^b to the second branch. The two orthogonal states
on each active link are labeled by q, and are exchanged by a local
swap. Normalization powers of √2 are omitted in all amplitudes. -/

def sign (x : Bool) : Int := if x then -1 else 1
def odd (n : Nat) : Bool := decide (n % 2 = 1)

theorem odd_step (m : Nat) : odd (m+1) = !(odd m) := by
  unfold odd
  by_cases h : m%2 = 1
  · have g : (m+1)%2 ≠ 1 := by omega
    simp [h,g]
  · have g : (m+1)%2 = 1 := by omega
    simp [h,g]

theorem sign_mul (x y : Bool) : sign x * sign y = sign (x ^^ y) := by
  cases x <;> cases y <;> decide

theorem phase (q : Bool) (m : Nat) : sign q ^ m = sign (q && odd m) := by
  induction m with
  | zero => simp [sign,odd]
  | succ m ih =>
    rw [Int.pow_succ,ih,sign_mul,odd_step]
    cases q <;> cases odd m <;> rfl

def coeff (b : Bool) (m : Nat) (q : Bool) :=
  sign (b && q) * sign q ^ m

-- The x-th local swap eigenbra is (⟨+| + sign x ⟨−|)/√2.
def overlap (q : Bool) : List Bool → Int
  | [] => 1
  | x :: xs => sign (q && x) * overlap q xs

def parity : List Bool → Bool
  | [] => false
  | x :: xs => x ^^ parity xs

theorem overlap_eq (q : Bool) (xs : List Bool) :
    overlap q xs = sign (q && parity xs) := by
  induction xs with
  | nil => cases q <;> rfl
  | cons x xs ih =>
    rw [overlap,ih,sign_mul,parity]
    cases q <;> cases x <;> cases parity xs <;> rfl

def amplitude (b : Bool) (m : Nat) (xs : List Bool) :=
  coeff b m false * overlap false xs + coeff b m true * overlap true xs

theorem readout (b : Bool) (m : Nat) (xs : List Bool) :
    amplitude b m xs = if (parity xs ^^ odd m) = b then 2 else 0 := by
  unfold amplitude coeff
  rw [phase,phase,overlap_eq,overlap_eq]
  cases b <;> cases odd m <;> cases parity xs <;> decide

theorem root_recovered (b : Bool) (s : List Nat) (xs : List Bool)
    (_h : strict s) (_ne : s ≠ []) (_n : xs.length = live s)
    (yes : amplitude b (interior s) xs ≠ 0) :
    (parity xs ^^ odd (interior s)) = b := by
  rw [readout] at yes
  split at yes
  · assumption
  · contradiction

/-! ## Partial trace
Trace out one live link at any chosen position. For a ket and bra on
which this link is live, the matrix unit |q⟩⟨p| contributes δ(q,p).
The remaining ket and bra may belong to *different* shapes, with m and
n interior contacts. The coefficient of every remaining branch
operator is independent of b. This requires a common missing link.
-/

def delta (x y : Bool) : Int := if x = y then 1 else 0

def traceFactor (q p : Bool) :=
  delta false q * delta false p + delta true q * delta true p

theorem trace_link (q p : Bool) : traceFactor q p = delta q p := by
  cases q <;> cases p <;> decide

def remaining (b : Bool) (m n : Nat) (q p : Bool) :=
  coeff b m q * coeff b n p * traceFactor q p

theorem lost_link (b : Bool) (m n : Nat) (q p : Bool) :
    remaining b m n q p = remaining false m n q p := by
  unfold remaining coeff
  rw [trace_link,phase,phase]
  cases b <;> cases q <;> cases p <;> cases odd m <;> cases odd n <;> decide

theorem same_shape (b : Bool) (m : Nat) (q p : Bool) :
    remaining b m m q p = delta q p := by
  unfold remaining coeff
  rw [trace_link,phase,phase]
  cases b <;> cases q <;> cases p <;> cases odd m <;> decide


/-! ## Coherent sums with different frontiers
For this cutoff a reader receives exactly links with tail column i < R.
An exterior pattern records just which tails carry at least one live
exterior link and their common q. This coarsening suffices, as distinct
patterns imply orthogonal physical link configurations. The proof handles
different missing links on different shapes. -/

def row (s : List Nat) (j : Nat) : Nat := s[j]?.getD 0

theorem row_zero (s : List Nat) : row s 0 = width s := by
  cases s <;> rfl

theorem row_bound (s : List Nat) (j : Nat) (h : strict s)
    (has : 0 < row s j) : j + row s j ≤ width s := by
  induction j generalizing s with
  | zero => simp [row_zero]
  | succ j ih =>
    cases s with
    | nil => simp [row] at has
    | cons w s =>
      obtain ⟨lt,t⟩ := h
      change 0 < row s j at has
      change j + 1 + row s j ≤ w
      have := ih s t has
      omega

def liveTail (s : List Nat) (j x : Nat) : Prop :=
  x < row s j ∧ (row s j ≤ x+1 ∨ (0 < x ∧ row s (j+1) ≤ x-1))

def fits (s : List Nat) (R : Nat) :=
  ∀ j x, liveTail s j x → j+x < R

theorem bottom_tail (s : List Nat) (pos : 0 < width s) :
    liveTail s 0 (width s - 1) := by
  unfold liveTail
  rw [row_zero]
  exact ⟨by omega, Or.inl (by omega)⟩

theorem radius (s : List Nat) (R : Nat) (h : strict s) :
    fits s R ↔ width s ≤ R := by
  constructor
  · intro f
    by_cases pos : 0 < width s
    · have := f _ _ (bottom_tail s pos)
      omega
    · omega
  · intro w j x tail
    have a := tail.1
    have b := row_bound s j h (by omega)
    omega

def exterior (s : List Nat) (R : Nat) (q : Bool) (j x : Nat) : Option Bool :=
  if x < row s j ∧ (row s j ≤ x+1 ∨ (0 < x ∧ row s (j+1) ≤ x-1)) ∧ R ≤ j+x
  then some q else none

theorem exterior_none (s : List Nat) (R : Nat) (q : Bool)
    (f : fits s R) (j x : Nat) : exterior s R q j x = none := by
  unfold exterior
  split
  · next t =>
    have := f j x ⟨t.1,t.2.1⟩
    have := t.2.2
    omega
  · rfl

theorem exterior_some (s : List Nat) (R : Nat) (q : Bool) (gt : R < width s) :
    exterior s R q 0 (width s-1) = some q := by
  unfold exterior
  rw [ite_eq_left]
  have t := bottom_tail s (by omega)
  exact ⟨t.1,t.2,by omega⟩

-- In a partial trace, no matrix unit joins a fitting shape and a
-- nonfitting one. It is enough to test the ket outside and bra inside.
theorem no_cross (s t : List Nat) (R : Nat) (q p : Bool)
    (gt : R < width s) (ht : strict t) (ft : width t ≤ R) :
    exterior s R q ≠ exterior t R p := by
  intro e
  have a := exterior_some s R q gt
  rw [e, exterior_none t R p ((radius t R ht).mpr ft)] at a
  contradiction

-- Even if no *particular* link is missing on every history,
-- nonorthogonal exterior configurations require equal q when the
-- first history overflows. The root bit then cancels exactly.
theorem overflow_same_q (s t : List Nat) (R : Nat) (q p : Bool)
    (gt : R < width s) (e : exterior s R q = exterior t R p) : q = p := by
  have a := exterior_some s R q gt
  rw [e] at a
  unfold exterior at a
  split at a
  · exact (Option.some.inj a).symm
  · contradiction

theorem overflow_loses_bit (b : Bool) (s t : List Nat) (R : Nat) (q p : Bool)
    (gt : R < width s) (e : exterior s R q = exterior t R p) :
    coeff b (interior s) q * coeff b (interior t) p =
    coeff false (interior s) q * coeff false (interior t) p := by
  have qp := overflow_same_q s t R q p gt e
  subst p
  have a := lost_link b (interior s) (interior t) q q
  simpa [remaining,trace_link,delta] using a


/-! ## The complementary current label
The empty state stores q in the seed, handled separately. For a nonempty
shape and R=r+1, at least one accessible link carries q precisely when
the cell (r+1,r) has not fired. This statement is geometric. -/

def visible (s : List Nat) (R : Nat) : Prop :=
  ∃ j x, liveTail s j x ∧ j+x < R

theorem positive (s : List Nat) (h : strict s) (ne : s ≠ []) : 0 < width s := by
  cases s with
  | nil => contradiction
  | cons w s =>
    obtain ⟨lt,_⟩ := h
    change 0 < w
    omega

theorem current_label (s : List Nat) (r : Nat) (h : strict s) (ne : s ≠ []) :
    visible s (r+1) ↔ row s r < 2 := by
  induction r generalizing s with
  | zero =>
    rw [row_zero]
    constructor
    · rintro ⟨j,x,a,t⟩
      have hj : j = 0 := by omega
      have hx : x = 0 := by omega
      subst j
      subst x
      unfold liveTail at a
      rw [row_zero] at a
      omega
    · intro a
      exact ⟨_,_,bottom_tail s (positive s h ne),by omega⟩
  | succ r ih =>
    cases s with
    | nil => contradiction
    | cons w s =>
      obtain ⟨lt,t⟩ := h
      change visible (w::s) (r+1+1) ↔ row s r < 2
      by_cases e : s = []
      · subst s
        constructor
        · intro _
          simp [row]
        · intro _
          by_cases c : w = 1
          · subst w
            exact ⟨0,0,by simp [liveTail,row],by omega⟩
          · have : 1 < w := by simp [width] at lt; omega
            exact ⟨0,1,by simp [liveTail,row,this],by omega⟩
      rw [← ih s t e]
      constructor
      · rintro ⟨j,x,a,b⟩
        cases j with
        | succ j =>
          exact ⟨j,x,show liveTail (w::s) (j+1) x from a,by omega⟩
        | zero =>
          have a' : x < w ∧ (w ≤ x+1 ∨ (0 < x ∧ row s 0 ≤ x-1)) := a
          rw [row_zero] at a'
          exact ⟨_,_,bottom_tail s (positive s t e),by omega⟩
      · rintro ⟨j,x,a,b⟩
        exact ⟨j+1,x,a,by omega⟩

end LiveAnswer
