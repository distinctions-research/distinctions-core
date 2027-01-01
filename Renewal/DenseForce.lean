module

public import Std

@[expose] public section

/-!
  Finite algebra and path counting for the shift estimate of Recursion LXVIII.
  All coefficient rings are explicit parameters. No norm inequalities, limit
  arguments or assumptions on a probability space are built into the code.
-/
namespace R68.Force

/-- Elementary operator laws. Multiplication need not be commutative. -/
class Ops (A : Type u) extends Add A, Neg A, Zero A, Mul A, OfNat A 1 where
  assoc (x y z : A) : (x + y) + z = x + (y + z)
  comm (x y : A) : x + y = y + x
  az (x : A) : x + 0 = x
  an (x : A) : x + (-x) = 0
  ma (x y z : A) : (x * y) * z = x * (y * z)
  mo (x : A) : x * 1 = x
  om (x : A) : 1 * x = x
  dl (x y z : A) : x * (y + z) = x * y + x * z
  dr (x y z : A) : (x + y) * z = x * z + y * z

section Algebra
open Ops
variable {A : Type u} [Ops A]
local instance : Std.Associative (α := A) (· + ·) := ⟨assoc⟩
local instance : Std.Commutative (α := A) (· + ·) := ⟨comm⟩

private theorem za (x : A) : 0 + x = x := by rw [comm, az]
private theorem na (x : A) : -x + x = 0 := by rw [comm, an]
private theorem cancel (x y z : A) (h : x + y = x + z) : y = z := by
  have p := congrArg (fun w => -x + w) h
  rwa [← assoc, ← assoc, na, za, za] at p

private theorem inverse_unique (x y : A) (h : x + y = 0) : y = -x :=
  cancel x _ _ (h.trans (an x).symm)

private theorem nn (x : A) : -(-x) = x := (inverse_unique (-x) x (na x)).symm
private theorem negzero : -(0 : A) = 0 := (inverse_unique 0 0 (az 0)).symm
private theorem negadd (x y : A) : -(x + y) = -x + -y := by
  symm
  apply inverse_unique
  calc
    _ = (x + -x) + (y + -y) := by ac_rfl
    _ = 0 := by rw [an, an, az]

private theorem mz (x : A) : x * 0 = 0 := by
  apply cancel (x * 0)
  rw [← dl, az, az]

private theorem zm (x : A) : 0 * x = 0 := by
  apply cancel (0 * x)
  rw [← dr, az, az]

private theorem mn (x y : A) : x * -y = -(x * y) := by
  apply inverse_unique
  rw [← dl, an, mz]

private theorem nm (x y : A) : -x * y = -(x * y) := by
  apply inverse_unique
  rw [← dr, an, zm]

/-- T is the inverse shift of S. -/
structure Inverse (S T : A) : Prop where
  st : S * T = 1
  ts : T * S = 1

def bracket (x y : A) := x * y + -(y * x)
def sandwich (T x : A) := T * x * T

/-- The integral multiple mX. -/
def copies (m : Nat) (x : A) : A :=
  match m with
  | 0 => 0
  | j + 1 => copies j x + x

/-- Qx + ... + Q^m x, for Qx = T x T. -/
def shiftedSum (T : A) (m : Nat) (x : A) : A :=
  match m with
  | 0 => 0
  | j + 1 => sandwich T (x + shiftedSum T j x)

/-- Unnormalized triangular correction m x + (m-1)Qx + ... + Q^(m-1)x. -/
def triangle (T : A) (m : Nat) (x : A) : A :=
  match m with
  | 0 => 0
  | j + 1 => copies (j+1) x + sandwich T (triangle T j x)

theorem sandwich_add (T x y : A) :
    sandwich T (x + y) = sandwich T x + sandwich T y := by
  simp only [sandwich, dl, dr]

theorem sandwich_bracket {S T : A} (h : Inverse S T) (x : A) :
    bracket (sandwich T x) S = sandwich T (bracket x S) := by
  unfold bracket sandwich
  rw [dl, dr, mn, nm]
  rw [ma (T*x) T S, h.ts, mo, ← ma S (T*x) T, ← ma S T x, h.st, om]
  rw [← ma T x S, ma (T*x) S T, h.st, mo, ← ma T S x, h.ts, om]

theorem bracket_left (x y z : A) :
    bracket (x + y) z = bracket x z + bracket y z := by
  simp only [bracket, dl, dr, negadd]
  ac_rfl

theorem bracket_right (x y z : A) :
    bracket x (y + z) = bracket x y + bracket x z := by
  simp only [bracket, dl, dr, negadd]
  ac_rfl

theorem shift_identity {S T : A} (h : Inverse S T) (x : A) :
    bracket (S + T) x = sandwich T (bracket x S) + -(bracket x S) := by
  rw [bracket_left, ← sandwich_bracket h]
  unfold bracket sandwich
  rw [ma (T*x) T S, h.ts, mo, ← ma S (T*x) T, ← ma S T x, h.st, om,
    negadd, nn]
  ac_rfl

theorem finite_telescope (T : A) (m : Nat) (x : A) :
    sandwich T (triangle T m x) + copies m x =
      triangle T m x + shiftedSum T m x := by
  induction m with
  | zero => simp only [triangle, shiftedSum, copies, sandwich, mz, zm]
  | succ m ih =>
    rw [triangle, shiftedSum, copies, sandwich_add]
    have e := congrArg (sandwich T) ih
    rw [sandwich_add, sandwich_add] at e
    rw [sandwich_add T (copies m x) x, sandwich_add T x (shiftedSum T m x)]
    calc
      _ = (sandwich T (sandwich T (triangle T m x)) + sandwich T (copies m x)) +
          (copies m x + x + sandwich T x) := by ac_rfl
      _ = _ := by rw [e]; ac_rfl

theorem copies_left (m : Nat) (x y : A) :
    bracket (copies m x) y = copies m (bracket x y) := by
  induction m with
  | zero => simp only [copies, bracket, zm, mz, negzero, az]
  | succ m ih => rw [copies, bracket_left, ih, copies]

theorem copies_right (m : Nat) (x y : A) :
    bracket x (copies m y) = copies m (bracket x y) := by
  induction m with
  | zero => simp only [copies, bracket, zm, mz, negzero, az]
  | succ m ih => rw [copies, bracket_right, ih, copies]

theorem triangle_bracket {S T : A} (h : Inverse S T) (m : Nat) (x : A) :
    bracket (triangle T m x) S = triangle T m (bracket x S) := by
  induction m with
  | zero => simp only [triangle, bracket, zm, mz, negzero, az]
  | succ m ih => rw [triangle, bracket_left, copies_left, sandwich_bracket h, ih, triangle]

theorem correction_bracket {S T : A} (h : Inverse S T) (m : Nat) (W : A) :
    bracket (S + T) (triangle T m W) + copies m (bracket W S) =
      shiftedSum T m (bracket W S) := by
  rw [shift_identity h, triangle_bracket h]
  calc
    _ = -(triangle T m (bracket W S)) +
          (sandwich T (triangle T m (bracket W S)) + copies m (bracket W S)) := by ac_rfl
    _ = _ := by rw [finite_telescope, ← assoc, na, za]

/-- D2 multiplied by m. The terms S and T commute only with each other.
    The Hamiltonian is unmodified, and the correction appears in the observable. -/
theorem D2 {S T : A} (h : Inverse S T) (m : Nat) (W : A) :
    bracket (S + T + W) (copies m S + triangle T m W) =
      shiftedSum T m (bracket W S) + bracket W (triangle T m W) := by
  have hc : bracket (S + T) S = 0 := by
    unfold bracket
    rw [dr, dl, h.st, h.ts, an]
  have hz : copies m (0 : A) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [copies, ih, az]
  rw [bracket_left, bracket_right, bracket_right W, copies_right, hc, hz,
      za, copies_right, ← assoc, correction_bracket h]

/-- D4 block splitting, without an illicit exchange of the middle factors. -/
theorem difference_split (x y z : A) :
    x*y + -(y*z) = (x + -y)*y + y*(y + -z) := by
  rw [dr, dl, nm, mn]
  symm
  calc
    _ = (x*y + -(y*z)) + (y*y + -(y*y)) := by ac_rfl
    _ = _ := by rw [an, az]

end Algebra


section Paths

/-- Choices i=0,...,m-1 encode the actual shifts j=i+1. True denotes
    the adjoint factor. The integer table coordinate can cross either seam. -/
def editBase (adj : Bool) (k : Int) (i : Nat) : Int :=
  if adj then k + i else k - (i + 1 : Int)

def target (adj : Bool) (k : Int) (i : Nat) : Int :=
  if adj then k + 2 * i + 1 else k - 2 * i - 1

def black (N : Nat) (adj : Bool) (k : Int) (i : Nat) : Int :=
  let d : Int := (N - 1 : Nat)
  d - editBase adj k i % d

theorem reverse_edit (a : Bool) (k : Int) (i : Nat) :
    target (!a) (target a k i) i = k ∧
      editBase (!a) (target a k i) i = editBase a k i := by
  cases a <;> simp only [target, editBase, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem black_period (N : Nat) (a : Bool) (k : Int) (i : Nat) :
    black N a (k + ((N * (N - 1) : Nat) : Int)) i = black N a k i := by
  have e : editBase a (k + ((N * (N - 1) : Nat) : Int)) i =
      editBase a k i + ((N * (N - 1) : Nat) : Int) := by
    unfold editBase
    split <;> omega
  dsimp only [black]
  rw [e, Int.natCast_mul, Int.mul_comm (N : Int), Int.add_mul_emod_self_left]

theorem black_valid {N : Nat} (hN : 2 ≤ N) (a : Bool) (k : Int) (i : Nat) :
    1 ≤ black N a k i ∧ black N a k i < N := by
  have lo := Int.emod_nonneg (editBase a k i) (by omega : ((N - 1 : Nat) : Int) ≠ 0)
  have hi := Int.emod_lt_of_pos (editBase a k i) (by omega : (0 : Int) < (N - 1 : Nat))
  dsimp only [black]
  omega

/-- At most one admissible choice can close any given open black label,
    regardless of the table reached by the earlier choices. -/
theorem second_choice_unique {N m i j : Nat} (hm : m < N - 1)
    (hi : i < m) (hj : j < m) (a : Bool) (k : Int)
    (h : black N a k i = black N a k j) : i = j := by
  let d : Int := (N - 1 : Nat)
  have eq : editBase a k i % d = editBase a k j % d := by
    dsimp only [black] at h
    unfold d
    omega
  have ei := Int.emod_eq_of_lt (a := (i : Int)) (by omega) (by unfold d; omega : (i : Int) < d)
  have ej := Int.emod_eq_of_lt (a := (j : Int)) (by omega) (by unfold d; omega : (j : Int) < d)
  have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq
  cases a
  · rw [show editBase false k i - editBase false k j = (j : Int) - i by
        simp only [editBase, Bool.false_eq_true, ite_false]; omega,
        ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ei, ej] at hz
    omega
  · rw [show editBase true k i - editBase true k j = (i : Int) - j by
        simp only [editBase, ite_true]; omega,
        ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ei, ej] at hz
    omega

/-- A site is outstanding precisely between an odd hit and its next hit. -/
def toggle (x : Int) (pending : List Int) : List Int :=
  if x ∈ pending then pending.erase x else x :: pending

theorem toggle_nodup (x : Int) {p : List Int} (hp : p.Nodup) : (toggle x p).Nodup := by
  unfold toggle
  split
  · exact hp.erase x
  · exact List.nodup_cons.mpr ⟨by assumption, hp⟩

theorem toggled_site (x : Int) {p : List Int} (hp : p.Nodup) :
    x ∈ toggle x p ↔ x ∉ p := by
  unfold toggle
  by_cases h : x ∈ p
  · rw [ite_eq_left h]; simp [hp.not_mem_erase, h]
  simp [h]

theorem untoggled_site {x y : Int} (h : y ≠ x) (p : List Int) :
    y ∈ toggle x p ↔ y ∈ p := by
  unfold toggle
  split
  · exact List.mem_erase_of_ne h
  simp [h]

/-- At most one closing branch per pending label. This estimate reserves
    m opening branches even if some possible choices were used to close. -/
private theorem branch_bound {xs : List Nat} (f : Nat → Int) (cost : Nat → Nat)
    (op cl : Nat) (p : List Int)
    (distinct : List.Pairwise (fun i j => f i ≠ f j) xs)
    (h : ∀ i ∈ xs, cost i ≤ if f i ∈ p then cl else op) :
    (xs.map cost).sum ≤ xs.length * op + p.length * cl := by
  induction xs generalizing p with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp distinct
    have head := h a (by simp)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    by_cases hh : f a ∈ p
    · rw [ite_eq_left hh] at head
      have tail := ih (p.erase (f a)) hs (by
        intro i hi
        simp only [List.mem_erase_of_ne (Ne.symm (ha i hi))]
        exact h i (List.mem_cons.mpr (Or.inr hi)))
      rw [List.length_erase_of_mem hh] at tail
      have e : (p.length - 1) * cl + cl = p.length * cl := by
        have := List.length_pos_of_mem hh
        rw [← Nat.succ_mul, show (p.length - 1).succ = p.length from by omega]
      omega
    · rw [ite_eq_right hh] at head
      have tail := ih p hs (fun i hi => h i (List.mem_cons.mpr (Or.inr hi)))
      omega

private theorem distinct_sites {N m : Nat} (hm : m < N - 1) (a : Bool) (k : Int) :
    List.Pairwise (fun i j => black N a k i ≠ black N a k j) (List.range m) := by
  suffices ∀ xs : List Nat, xs.Nodup → (∀ i ∈ xs, i < m) →
      List.Pairwise (fun i j => black N a k i ≠ black N a k j) xs from
    this _ List.nodup_range (fun _ h => List.mem_range.mp h)
  intro xs
  induction xs with
  | nil => intro _ _; exact .nil
  | cons i xs ih =>
    intro hnd hall
    obtain ⟨hi, hxs⟩ := List.nodup_cons.mp hnd
    have ht : ∀ j ∈ xs, j < m := fun j hj => hall j (List.mem_cons.mpr (Or.inr hj))
    refine List.pairwise_cons.mpr ⟨?_, ih hxs ht⟩
    intro j hj e
    have h := second_choice_unique hm (hall i (by simp)) (ht j hj) a k e
    exact hi (h.symm ▸ hj)


/-- Read a fixed sequence of forward and adjoint factors right to left.
    Count all choices yielding no outstanding black site. There is no final
    table restriction in this count, so return-to-origin can only reduce it. -/
def evenPaths (N m : Nat) : List Bool → Int → List Int → Nat
  | [], _, p => if p.length = 0 then 1 else 0
  | a :: rest, k, p =>
      ((List.range m).map (fun i =>
        evenPaths N m rest (target a k i) (toggle (black N a k i) p))).sum

/-- The continuation bound with t steps left and n unmatched labels. -/
def budget (m : Nat) : Nat → Nat → Nat
  | 0, n => if n = 0 then 1 else 0
  | t+1, n => m * budget m t (n+1) + n * budget m t (n-1)

theorem paths_le_budget {N m : Nat} (hm : m < N - 1) (steps : List Bool)
    (k : Int) (p : List Int) :
    evenPaths N m steps k p ≤ budget m steps.length p.length := by
  induction steps generalizing k p with
  | nil => simp only [evenPaths, List.length_nil, budget, Nat.le_refl]
  | cons a rest ih =>
    rw [evenPaths, List.length_cons, budget]
    have h := branch_bound (black N a k)
      (fun i => evenPaths N m rest (target a k i) (toggle (black N a k i) p))
      (budget m rest.length (p.length+1)) (budget m rest.length (p.length-1))
      p (distinct_sites hm a k) (by
        intro i _
        have e := ih (target a k i) (toggle (black N a k i) p)
        by_cases hit : black N a k i ∈ p
        · rw [ite_eq_left hit]
          simp only [toggle, ite_eq_left hit, List.length_erase_of_mem hit] at e
          simpa only [toggle, ite_eq_left hit] using e
        rw [ite_eq_right hit]
        simp only [toggle, ite_eq_right hit, List.length_cons] at e
        simpa only [toggle, ite_eq_right hit] using e)
    rwa [List.length_range] at h

/-- One already open label may be paired with any of the remaining t+1
    positions. This algebraic identity solves the continuation recurrence. -/
theorem budget_open (m t n : Nat) :
    budget m (t+1) (n+1) = (t+1) * budget m t n := by
  induction t generalizing n with
  | zero =>
    cases n <;> simp [budget]
  | succ t ih =>
    rw [budget, Nat.add_sub_cancel, ih (n+1), Nat.succ_mul n, Nat.succ_mul (t+1)]
    have aux : n * budget m (t+1) n = (t+1) * (n * budget m t (n-1)) := by
      cases n with
      | zero => simp
      | succ n =>
        rw [ih n, Nat.succ_sub_one]
        ac_rfl
    rw [aux, ← Nat.add_assoc]
    congr 1
    rw [budget, Nat.mul_add]
    ac_rfl

/-- (2r-1)!!, with the empty product at r=0. -/
def pairings : Nat → Nat
  | 0 => 1
  | r+1 => (2*r+1) * pairings r

theorem budget_empty (m r : Nat) : budget m (2*r) 0 = pairings r * m^r := by
  induction r with
  | zero => simp [budget, pairings]
  | succ r ih =>
    rw [show 2 * (r+1) = (2*r+1)+1 by omega, budget, Nat.zero_mul, Nat.add_zero,
        budget_open m (2*r) 0, ih, pairings, Nat.pow_succ]
    ac_rfl

theorem pairings_bound (r : Nat) : pairings r ≤ (2*r)^r := by
  induction r with
  | zero => simp [pairings]
  | succ r ih =>
    rw [pairings, Nat.pow_succ, Nat.mul_comm (2*r+1)]
    exact Nat.mul_le_mul (Nat.le_trans ih (Nat.pow_le_pow_left (by omega) r)) (by omega)

/-- D3 combinatorial core for any direction sequence, in particular the
    alternating one, with all table dependence retained in the recursion. -/
theorem D3_count {N m r : Nat} (hm : m < N - 1)
    (steps : List Bool) (hs : steps.length = 2*r) (k : Int) :
    evenPaths N m steps k [] ≤ pairings r * m^r ∧
      pairings r * m^r ≤ (2*r)^r * m^r := by
  have h := paths_le_budget hm steps k []
  rw [hs, List.length_nil, budget_empty] at h
  exact ⟨h, Nat.mul_le_mul_right (m^r) (pairings_bound r)⟩

end Paths


section Parity
open Ops
variable {A : Type u} [Ops A]

def graded (P : Int → A) (p : List Int) (X : A) : Prop :=
  ∀ b, P b * X = if b ∈ p then -(X * P b) else X * P b

def oneHit (P : Int → A) (x : Int) (X : A) : Prop :=
  ∀ b, P b * X = if b = x then -(X * P b) else X * P b

theorem initial_grade (P : Int → A) : graded P [] 1 := by
  intro b
  simp only [List.not_mem_nil, ite_false, mo, om]

theorem extend_grade {P : Int → A} {p : List Int} {x : Int} {X Y : A}
    (hp : p.Nodup) (hx : oneHit P x X) (hy : graded P p Y) :
    graded P (toggle x p) (X * Y) := by
  intro b
  rw [← ma, hx b]
  by_cases e : b = x
  · subst b
    have ht := toggled_site x hp
    by_cases he : x ∈ p
    · have hne : x ∉ toggle x p := fun h => ht.mp h he
      rw [ite_eq_left rfl, ite_eq_right hne, nm, ma X, hy x, ite_eq_left he, mn, nn, ma]
    have hh := ht.mpr he
    rw [ite_eq_left rfl, ite_eq_left hh, nm, ma X, hy x, ite_eq_right he, ma]
  have ht := untoggled_site e p
  rw [ite_eq_right e, ma X, hy b]
  by_cases hb : b ∈ p
  · rw [ite_eq_left hb, ite_eq_left (ht.mpr hb), mn, ma]
  rw [ite_eq_right hb, ite_eq_right (fun h => hb (ht.mp h)), ma]

variable {B : Type v} [Neg B] [Zero B]

structure TraceLaws (tr : A → B) : Prop where
  cycle (x y : A) : tr (x*y) = tr (y*x)
  sign (x : A) : tr (-x) = -tr x
  noTwo (v : B) : v = -v → v = 0

theorem odd_trace_zero {P : Int → A} {p : List Int} {X : A} {b : Int}
    {tr : A → B} (ht : TraceLaws tr) (hp : P b * P b = 1)
    (hx : graded P p X) (hb : b ∈ p) : tr X = 0 := by
  apply ht.noTwo
  calc
    tr X = tr (P b * (P b * X)) := by rw [← ma, hp, om]
    _ = tr ((P b * X) * P b) := ht.cycle _ _
    _ = -tr X := by rw [hx b, ite_eq_left hb, nm, ma, hp, mo, ht.sign]

end Parity

/-! D1 power arithmetic. N, g, inverse coupling and m have exponents
    D, G, H, M in common rational units. The costs below are doubled.
    This does not assert estimates for the logarithmic factors. -/
def costs (D G H M : Int) : Int × Int × Int :=
  (D + 2*M - 2*H, 2*D + 2*G - 2*H - M, 3*D + 2*G + 4*M - 4*H)

def decays (D G H M : Int) : Prop :=
  let e := costs D G H M
  e.1 < 0 ∧ e.2.1 < 0 ∧ e.2.2 < 0

theorem example_exponents :
    costs 100 4 96 18 = (-56,-2,-4) ∧ decays 100 4 96 18 ∧
      (100+4-96 : Int) = 8 ∧ (100-96 : Int) = 4 := by unfold decays costs; decide

theorem necessary_power {D G H M : Int} (h : decays D G H M) :
    11*D + 10*G < 12*H := by
  dsimp only [decays, costs] at h
  omega

theorem balanced_window {D G H : Int} (hd : 0 < D) (hg : 0 ≤ G) :
    decays (6*D) (6*G) (6*H) (D+2*G) ↔ 11*D + 10*G < 12*H := by
  dsimp only [decays, costs]
  omega

theorem fast_contact_limit {D G H M : Int} (h : decays D G H M) (hh : H < D) :
    10*G < D := by
  have := necessary_power h
  omega

theorem fast_contact_choice {D G : Int} (hg : 0 < G) (h : 10*G < D) :
    decays (24*D) (24*G) (23*D+10*G) (4*D+8*G) ∧
    23*D+10*G < 24*D ∧ 0 < 4*D+8*G ∧ 4*D+8*G < 24*D := by
  dsimp only [decays, costs]
  omega

end R68.Force

