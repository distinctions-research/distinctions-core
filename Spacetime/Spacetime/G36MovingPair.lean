module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Gravity XXXVI, Forced §4 and Two §1. On a fixed alternating background,
resonance of the split and middle words plus absence of an eight-hop
exchange already forces strict savings from clustering at **every**
admissible load. The local obstruction is phrased as absence of a path.
Converting a vanishing matrix entry to this assumption needs the separate
fermionic sign argument. Deriving resonance from delivery is also separate.
-/
@[expose] public section
namespace G36.MovingPair

/-- The two price rows in the order 00, 01, 02, 11, 12, 22 are
(a,0,b,c,d,e) and (0,f,g,0,h,i). Only f needs a sign assumption. -/
structure Prices where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ

inductive Site where
  | hole | up | down | pair
  deriving DecidableEq, BEq
open Site

def near (p : Prices) : Site → Site → ℝ
  | hole, hole => p.a
  | hole, pair | pair, hole => p.b
  | hole, _ | _, hole => 0
  | pair, pair => p.e
  | pair, _ | _, pair => p.d
  | _, _ => p.c

def far (p : Prices) : Site → Site → ℝ
  | hole, hole => 0
  | hole, pair | pair, hole => p.g
  | hole, _ | _, hole => p.f
  | pair, pair => p.i
  | pair, _ | _, pair => p.h
  | _, _ => 0

def bits : Site → Bool × Bool
  | hole => (false,false)
  | up => (true,false)
  | down => (false,true)
  | pair => (true,true)

/-- Exactly one spin hops in either direction. Its occupation bits differ
and swap, while the other spin's bits stay fixed at both sites. -/
def hop (x y a b : Site) : Bool :=
  ((bits x).1 != (bits y).1 &&
    bits a == ((bits y).1,(bits x).2) && bits b == ((bits x).1,(bits y).2)) ||
  ((bits x).2 != (bits y).2 &&
    bits a == ((bits x).1,(bits y).2) && bits b == ((bits y).1,(bits x).2))

/-- Five sites from the left hole through the right hole. -/
structure Window where
  a : Site
  b : Site
  c : Site
  d : Site
  e : Site

def step (x y : Window) : Bool :=
  (hop x.a x.b y.a y.b && x.c == y.c && x.d == y.d && x.e == y.e) ||
  (hop x.b x.c y.b y.c && x.a == y.a && x.d == y.d && x.e == y.e) ||
  (hop x.c x.d y.c y.d && x.a == y.a && x.b == y.b && x.e == y.e) ||
  (hop x.d x.e y.d y.e && x.a == y.a && x.b == y.b && x.c == y.c)

/-- Sum every bond meeting the window. The two nearest outside sites on
each side are a single worker followed by a hole. -/
def price (p : Prices) (x : Window) : ℝ :=
  near p up x.a + near p x.a x.b + near p x.b x.c +
  near p x.c x.d + near p x.d x.e + near p x.e up +
  far p hole x.a + far p up x.b + far p x.a x.c +
  far p x.b x.d + far p x.c x.e + far p x.d up + far p x.e hole

inductive Path (p : Prices) : ℕ → Window → Window → Prop where
  | stop (x) : Path p 0 x x
  | move {n x y z} (legal : step x y = true) (flat : price p x = price p y)
      (rest : Path p n y z) : Path p (n+1) x z

def launch : Window := ⟨hole,up,pair,down,hole⟩
def splitRight : Window := ⟨hole,up,down,pair,hole⟩
def middle : Window := ⟨hole,up,down,down,up⟩
def distant : Window := ⟨up,down,hole,down,up⟩
def exchange : Window := ⟨hole,down,pair,up,hole⟩

theorem launch_price (p : Prices) : price p launch = 2 * (p.d + p.g) := by
  simp only [price, launch, near, far]
  ring

theorem middle_price (p : Prices) : price p middle = 4 * p.c + 2 * p.f := by
  simp only [price, middle, near, far]
  ring

/-- The two extras are four sites apart and occupy original holes. -/
theorem separation_cost (p : Prices) (mid : price p middle = price p launch) :
    price p distant - price p launch = 2 * p.f := by
  rw [← mid, middle_price]
  simp only [price, distant, near, far]
  ring

/-- The explicit exchange of the marked spins on the two flanking workers.
All eight hops preserve price if the three words resonate and f vanishes. -/
theorem exchange_path (p : Prices)
    (split : price p splitRight = price p launch)
    (mid : price p middle = price p launch) (zero : p.f = 0) :
    Path p 8 launch exchange := by
  refine .move (y := splitRight) (by decide) split.symm ?_
  refine .move (y := middle) (by decide) (split.trans mid.symm) ?_
  refine .move (y := ⟨up,hole,down,down,up⟩) (by decide) ?_ ?_
  · simp only [price, middle, near, far, zero]
    ring
  refine .move (y := distant) (by decide) ?_ ?_
  · simp only [price, distant, near, far, zero]
    ring
  refine .move (y := ⟨up,down,down,hole,up⟩) (by decide) ?_ ?_
  · simp only [price, distant, near, far, zero]
    ring
  refine .move (y := ⟨up,down,down,up,hole⟩) (by decide) ?_ ?_
  · simp only [price, near, far, zero]
    ring
  refine .move (y := ⟨hole,pair,down,up,hole⟩) (by decide) ?_ ?_
  · have eq := mid.trans split.symm
    simp only [price, middle, splitRight, near, far] at eq ⊢
    linarith
  refine .move (y := exchange) (by decide) ?_ (.stop _)
  simp only [price, exchange, launch, splitRight, near, far] at split ⊢
  linarith

theorem mismatch_positive (p : Prices) (h : 0 ≤ p.f)
    (split : price p splitRight = price p launch)
    (mid : price p middle = price p launch)
    (blocked : ¬ Path p 8 launch exchange) : 0 < p.f :=
  lt_of_le_of_ne h (fun e => blocked (exchange_path p split mid e.symm))

/-! Each list entry below is the occupation of a hole-sublattice site.
Between consecutive entries sits a single worker. One additional site on
the hole sublattice stays vacant and serves as the cut of the cyclic list.
The previous occupant is carried in the first argument of `chain`. Each
entry pays for its two adjacent workers and the preceding distance-two
bond. The final term closes the ring. Worker-worker bonds are free. -/

def chain (p : Prices) : Site → List Site → ℝ
  | left, [] => far p left hole
  | left, x :: xs => far p left x + 2 * near p up x + chain p x xs

def load : List Site → ℕ
  | [] => 0
  | x :: xs => ((bits x).1.toNat + (bits x).2.toNat) + load xs

/-- A separated launch followed by a mandatory empty site, with any
number of extra empty sites. With 2m < n there is always a spare
vacancy at which to cut, chosen at the end of a gap of length ≥ 2. -/
inductive Apart : ℕ → List Site → Prop where
  | nil : Apart 0 []
  | skip {m xs} : Apart m xs → Apart m (hole :: xs)
  | add {m xs} : Apart m xs → Apart (m+1) (pair :: hole :: xs)

theorem Apart.size {m xs} (sep : Apart m xs) : 2*m ≤ xs.length ∧ load xs = 2*m := by
  induction sep with
  | nil => exact ⟨le_rfl, rfl⟩
  | skip _ ih =>
    simp only [List.length_cons, load, bits, Bool.toNat, Bool.cond_false, ih.2]
    omega
  | add _ ih =>
    simp only [List.length_cons, load, bits, Bool.toNat, Bool.cond_false, Bool.cond_true, ih.2]
    omega

theorem Apart.energy (p : Prices) {m xs} (sep : Apart m xs) :
    chain p hole xs = (m : ℝ) * price p launch := by
  rw [launch_price]
  induction sep with
  | nil => simp [chain, far]
  | skip _ ih =>
    simp only [chain, near, far, ih]
    ring
  | add _ ih =>
    simp only [chain, near, far, ih, Nat.cast_succ]
    ring

/-- A block of k occupied hole sites followed by q empty sites. -/
def block (k q : ℕ) : List Site :=
  List.replicate k up ++ List.replicate q hole

theorem block_load (k q : ℕ) : load (block k q) = k := by
  induction k with
  | zero =>
    simp only [block, List.replicate_zero, List.nil_append]
    induction q with
    | zero => rfl
    | succ q ih => simp [List.replicate_succ, load, bits, ih]
  | succ k ih =>
    unfold block at *
    rw [List.replicate_succ, List.cons_append]
    simp only [load, bits, Bool.toNat, Bool.cond_false, Bool.cond_true, ih]
    omega

theorem empty_tail (p : Prices) (q : ℕ) : chain p hole (List.replicate q hole) = 0 := by
  induction q with
  | zero => rfl
  | succ q ih => simp [List.replicate_succ, chain, near, far, ih]

theorem block_tail (p : Prices) (k q : ℕ) :
    chain p up (block k q) = 2 * (k : ℝ) * p.c + p.f := by
  induction k with
  | zero =>
    cases q with
    | zero => simp [block, chain, far]
    | succ q => simp [block, List.replicate_succ, chain, near, far, empty_tail]
  | succ k ih =>
    unfold block at *
    rw [List.replicate_succ, List.cons_append]
    simp only [chain, near, far, ih, Nat.cast_succ]
    ring

theorem block_price (p : Prices) {m : ℕ} (hm : 0 < m) (q : ℕ) :
    chain p hole (block (2*m) q) = 4 * (m : ℝ) * p.c + 2 * p.f := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, 2*m = k+1 := ⟨2*m-1, by omega⟩
  have h : 2 * (m : ℝ) = k + 1 := by exact_mod_cast hk
  rw [hk]
  change chain p hole (up :: block k q) = _
  rw [chain, block_tail]
  simp only [near, far]
  linarith [congrArg (fun z => z * p.c) h]

/-- A strict same-load competitor, with the exact energy saving. Neither
global optimality of the block nor a mechanism that dissipates energy is
required or asserted. -/
theorem clustering (p : Prices) (hf : 0 ≤ p.f)
    (split : price p splitRight = price p launch)
    (mid : price p middle = price p launch)
    (blocked : ¬ Path p 8 launch exchange)
    {m xs} (hm : 1 < m) (sep : Apart m xs) :
    let ys := block (2*m) (xs.length - 2*m)
    ys.length = xs.length ∧ load ys = load xs ∧
      chain p hole xs - chain p hole ys = 2 * p.f * ((m : ℝ)-1) ∧
      chain p hole ys < chain p hole xs := by
  have hm' : 0 < m := by omega
  have gain : 0 < 2 * p.f * ((m : ℝ)-1) :=
    mul_pos (mul_pos (by norm_num) (mismatch_positive p hf split mid blocked))
      (sub_pos.mpr (by exact_mod_cast hm))
  have gap : chain p hole xs - chain p hole (block (2*m) (xs.length - 2*m)) =
      2 * p.f * ((m : ℝ)-1) := by
    rw [sep.energy p, ← mid, middle_price, block_price p hm']
    ring
  exact ⟨by simp only [block, List.length_append, List.length_replicate]
            exact Nat.add_sub_of_le sep.size.1,
    (block_load _ _).trans sep.size.2.symm, gap, sub_pos.mp (gap.symm ▸ gain)⟩

/-- A single local minimality comparison replaces *all* price sign
assumptions. The same measured separation penalty pays for each extra
pair beyond the first in the clustered comparison. -/
theorem savings_from_local_test (p : Prices)
    (minimum : price p launch ≤ price p distant)
    (split : price p splitRight = price p launch)
    (mid : price p middle = price p launch)
    (blocked : ¬ Path p 8 launch exchange)
    {m xs} (hm : 1 < m) (sep : Apart m xs) :
    ∃ ys : List Site, ys.length = xs.length ∧ load ys = load xs ∧
      chain p hole xs - chain p hole ys =
        (price p distant - price p launch) * ((m : ℝ) - 1) ∧
      chain p hole ys < chain p hole xs := by
  have cost := separation_cost p mid
  have hf : 0 ≤ p.f := by linarith
  obtain ⟨len, amount, gap, strict⟩ := clustering p hf split mid blocked hm sep
  exact ⟨_, len, amount, cost.symm ▸ gap, strict⟩

end G36.MovingPair
