module

public import Distinctions.Observer.RallyTransferStrip
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# How likely is succession after turning across older departures?

A cut retains both exposed sides of the rectangle. New particles cross
the older outputs before reaching the active pair. A turn exchanges the
roles of the sides. All weights below count independent uniform *edge*
keys, while the signs can be chosen from the current cut.
-/

namespace Distinctions.Observer.RallyTransfer

open Finset

/-- Read each list in the order a new particle meets its members.
The active side consists of `before` followed by the pair. -/
structure Cut where
  before : List Particle
  pair : Pair
  other : List Particle

def target (w : Pair) : Triple :=
  let k := w.1.1
  (xor k 3,xor k 2,k)

def safe (w : Pair) (x : Key) : Bool :=
  let k := w.1.1
  x == xor k 1 || x == xor k 2 || x == xor k 7

/-- Cross one more strip in the same direction. The departing visitor
will be in the path of a later arrival from the opposite side. -/
def straight (s : Cut) (h : List Particle) (x : Particle) : Cut :=
  let r := visit s.pair.1 s.pair.2 x
  ⟨h,(r.1,r.2.1),s.other ++ [r.2.2]⟩

/-- After X,Y,Z cross the pair, Y and Z become the active pair.
The next new particle meets the opposite side and X before Y and Z.
The original residents now follow the updated old strip on the other side. -/
def bend (s : Cut) (h : List Particle) (d : Departures) : Cut :=
  let r := run s.pair.1 s.pair.2 d.1 d.2.1 d.2.2
  ⟨s.other ++ [r.2.2.1],r.2.2.2,h ++ [r.1,r.2.1]⟩

private theorem idle_contact (k x : Key) (hx : x = xor k 1 ∨ x = xor k 7)
    (a u : Bool) : gate (k,a) (x,u) = ((k,a),(x,u)) := by
  have table : ∀ i j : Key, j = xor i 1 ∨ j = xor i 7 →
      keys i j = (i,j) ∧ op i j = .idle := by decide
  obtain ⟨t,o⟩ := table k x hx
  change combine (keys k x) ((op k x).act (a,u)) = _
  rw [t,o]
  rfl

def reply (w : Pair) (r : Bool) (x : Particle) : Particle :=
  (x.1,if x.1 = xor w.1.1 2 then x.2 ^^ r else x.2)

theorem safe_visit {w : Pair} {r : Bool} (hw : carries w r)
    (x : Particle) (hx : safe w x.1) :
    visit w.1 w.2 x = (w.1,w.2,reply w r x) := by
  obtain ⟨k,a,b,hk,rfl,rfl⟩ := hw
  obtain ⟨x,u⟩ := x
  simp [safe] at hx
  have dif : ∀ i : Key, xor i 1 ≠ xor i 2 ∧ xor i 7 ≠ xor i 2 := by decide
  rcases hx with (rfl | rfl) | rfl
  · simp only [visit, idle_contact k _ (Or.inl rfl),reply,if_neg (dif k).1]
  · simp [service k hk,reply]
  · simp only [visit, idle_contact k _ (Or.inr rfl),reply,if_neg (dif k).2]

theorem straight_pair {s : Cut} {r : Bool} (hs : carries s.pair r)
    (h : List Particle) (x : Particle) (hx : safe s.pair x.1) :
    (straight s h x).pair = s.pair := by
  simp only [straight,safe_visit hs x hx]

theorem bend_preserves {s : Cut} {r : Bool} (hs : carries s.pair r)
    (h : List Particle) (d : Departures) (hd : readKeys d = target s.pair) :
    carries (bend s h d).pair r := by
  obtain ⟨⟨x,c⟩,⟨y,f⟩,⟨z,g⟩⟩ := d
  simp only [readKeys,target,Prod.mk.injEq] at hd
  obtain ⟨rfl,rfl,rfl⟩ := hd
  exact handover_preserves hs (c,f,g)

/-- The departed X and the last old resident have different roles.
The last old resident has the new common key. Its contact with Y and Z
therefore cannot be a safe predecessor on their own rays. -/
theorem exclusive_parent {s : Cut} {r : Bool} (hs : carries s.pair r)
    (h : List Particle) (d : Departures) (hd : readKeys d = target s.pair) :
    ∃ b, (bend s h d).other.getLast? = some b ∧
      b.1 = (bend s h d).pair.1.1 ∧ safe (bend s h d).pair b.1 = false := by
  obtain ⟨k,a,b,hk,e,_⟩ := hs
  obtain ⟨⟨x,c⟩,⟨y,f⟩,⟨z,g⟩⟩ := d
  simp only [readKeys,e,target,Prod.mk.injEq] at hd
  obtain ⟨h₁,h₂,h₃⟩ := hd
  subst x y z
  have diag : ∀ i : Key, safe ((i,false),(i,false)) i = false := by decide
  simp only [bend,e,transfer k hk]
  exact ⟨(xor k 1,f ^^ g),by simp,rfl,diag (xor k 1)⟩

noncomputable section

abbrev Weight := Cut → ℝ

/-- Count a safe visit, then evaluate the continuation at the updated cut. -/
def stay (sign : Cut → Bool) (f : Weight) (s : Cut) : ℝ :=
  (∑ x : Key,
    let q := sweep s.before (x, sign s)
    if safe s.pair q.2.1 then f (straight s q.1 q.2) else 0) / 8

/-- Count the specified transfer, not merely the presence of a working exit. -/
def turn (signs : Cut → Visitors) (f : Weight) (s : Cut) : ℝ :=
  (∑ u : Triple,
    let q := arrive s.before (signs s) u
    if readKeys q.2 = target s.pair then f (bend s q.1 q.2) else 0) / 512

/-- A continuation has the same weight at every cut carrying this bit. -/
def UniformOn (r : Bool) (f : Weight) (c : ℝ) : Prop :=
  ∀ s : Cut, carries s.pair r → f s = c

variable {r : Bool} {f : Weight} {c : ℝ}

theorem UniformOn.stay (hf : UniformOn r f c) (sign : Cut → Bool) :
    UniformOn r (stay sign f) (3/8 * c) := by
  intro s hs
  let g : Key → ℝ := fun x => if safe s.pair x then c else 0
  have count : #{x : Key | safe s.pair x} = 3 := by
    have table : ∀ k : Key, #{x : Key | safe ((k,false),(k,false)) x} = 3 := by decide
    exact table s.pair.1.1
  have law : (∑ x, g (path s.before x)) = 3 * c := by
    rw [Equiv.sum_comp]
    simp [g, ← sum_filter,count]
  unfold RallyTransfer.stay
  suffices (∑ x : Key, if safe s.pair (sweep s.before (x,sign s)).2.1 then
      f (straight s (sweep s.before (x,sign s)).1 (sweep s.before (x,sign s)).2)
      else 0) = ∑ x, g (path s.before x) by
    dsimp only
    rw [this,law]
    ring
  apply sum_congr rfl
  intro x _
  change _ = g (path s.before (x,sign s).1)
  rw [← sweep_key]
  unfold g
  split
  · next hx => exact hf _ (by rw [straight_pair hs _ _ hx]; exact hs)
  · rfl

theorem UniformOn.turn (hf : UniformOn r f c) (signs : Cut → Visitors) :
    UniformOn r (turn signs f) (1/512 * c) := by
  intro s hs
  let g : Triple → ℝ := fun u => if u = target s.pair then c else 0
  let q := arrive s.before (signs s)
  have law : (∑ u, g (readKeys (q u).2)) = c := by
    rw [triangular_law s.before (signs s) g]
    simp [g]
  have step : (∑ u, if readKeys (q u).2 = target s.pair then
      f (bend s (q u).1 (q u).2) else 0) = ∑ u, g (readKeys (q u).2) := by
    apply sum_congr rfl
    intro u _
    unfold g
    split
    · next hu => exact hf _ (bend_preserves hs _ _ hu)
    · rfl
  unfold RallyTransfer.turn
  dsimp only
  rw [step,law]
  ring


/-- Iteration counts fresh edge inputs at each stage, even though the
next strip and the next signs can depend on the whole cut. -/
theorem UniformOn.iterate (hf : UniformOn r f c)
    {op : Weight → Weight} {a : ℝ}
    (law : ∀ {u d}, UniformOn r u d → UniformOn r (op u) (a * d)) (n : ℕ) :
    UniformOn r (op^[n] f) (a ^ n * c) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact law ih

/-- Sum disjoint cases by the number of safe visits before the transfer. -/
def eventual (sign : Cut → Bool) (signs : Cut → Visitors) (f : Weight) (s : Cut) : ℝ :=
  ∑' j : ℕ, (stay sign)^[j] (turn signs f) s

theorem UniformOn.waiting (hf : UniformOn r f c)
    (sign : Cut → Bool) (signs : Cut → Visitors) {s : Cut} (hs : carries s.pair r) :
    HasSum (fun j : ℕ => (RallyTransfer.stay sign)^[j] (RallyTransfer.turn signs f) s) (1/320 * c) := by
  have geom := (hasSum_geometric_of_lt_one (r := (3:ℝ)/8)
    (by norm_num) (by norm_num)).mul_right (1/512 * c)
  have values : (fun j : ℕ => (RallyTransfer.stay sign)^[j] (RallyTransfer.turn signs f) s) =
      fun j : ℕ => ((3:ℝ)/8) ^ j * (1/512 * c) := by
    funext j
    exact (hf.turn signs).iterate (fun h => h.stay sign) j s hs
  rw [values]
  convert geom using 1
  ring

theorem UniformOn.eventual (hf : UniformOn r f c)
    (sign : Cut → Bool) (signs : Cut → Visitors) :
    UniformOn r (eventual sign signs f) (1/320 * c) :=
  fun _ hs => (hf.waiting sign signs hs).tsum_eq

/-- One certified edge, either a safe step or an immediate transfer.
The first visitor keys accepted by these tests are disjoint. -/
def edge (sign : Cut → Bool) (signs : Cut → Visitors) (f : Weight) (s : Cut) : ℝ :=
  stay sign f s + turn signs f s

theorem disjoint_first (w : Pair) : safe w (target w).1 = false :=
  (show ∀ k : Key, safe ((k,false),(k,false)) (xor k 3) = false by decide) w.1.1

theorem UniformOn.edge (hf : UniformOn r f c)
    (sign : Cut → Bool) (signs : Cut → Visitors) :
    UniformOn r (edge sign signs f) (193/512 * c) := by
  intro s hs
  unfold RallyTransfer.edge
  rw [hf.stay sign s hs,hf.turn signs s hs]
  ring

/-- Weight the leaves by one to count all successful extensions. -/
theorem route_rates (sign : Cut → Bool) (signs : Cut → Visitors)
    (s : Cut) (hs : carries s.pair r) (g : ℕ) :
    (turn signs)^[g] (fun _ => 1) s = ((1:ℝ)/512) ^ g ∧
    (eventual sign signs)^[g] (fun _ => 1) s = ((1:ℝ)/320) ^ g ∧
    (edge sign signs)^[g] (fun _ => 1) s = ((193:ℝ)/512) ^ g := by
  have unit : UniformOn r (fun _ => 1) 1 := fun _ _ => rfl
  have tr := unit.iterate (op := turn signs) (a := 1/512) (fun h => h.turn signs) g s hs
  have ev := unit.iterate (op := eventual sign signs) (a := 1/320)
    (fun h => h.eventual sign signs) g s hs
  have ed := unit.iterate (op := edge sign signs) (a := 193/512)
    (fun h => h.edge sign signs) g s hs
  simp only [mul_one] at tr ev ed
  exact ⟨tr,ev,ed⟩

/-- The current node counts as one. Sum the tail weights for all later nodes. -/
theorem mean_nodes (sign : Cut → Bool) (signs : Cut → Visitors)
    (s : Cut) (hs : carries s.pair r) :
    HasSum (fun j : ℕ => (edge sign signs)^[j] (fun _ => 1) s) (512/319) := by
  have values : (fun j : ℕ => (edge sign signs)^[j] (fun _ => 1) s) =
      fun j : ℕ => ((193:ℝ)/512) ^ j :=
    funext fun j => (route_rates sign signs s hs j).2.2
  rw [values]
  convert hasSum_geometric_of_lt_one (r := (193:ℝ)/512) (by norm_num) (by norm_num) using 1
  norm_num

/-- Count future changes of carriers by summing the tails for one or more turns. -/
theorem mean_changes (sign : Cut → Bool) (signs : Cut → Visitors)
    (s : Cut) (hs : carries s.pair r) :
    HasSum (fun j : ℕ => (eventual sign signs)^[j+1] (fun _ => 1) s) (1/319) := by
  have values : (fun j : ℕ => (eventual sign signs)^[j+1] (fun _ => 1) s) =
      fun j : ℕ => ((1:ℝ)/320) ^ j * (1/320) := by
    funext j
    rw [(route_rates sign signs s hs (j+1)).2.1,pow_succ]
  rw [values]
  convert (hasSum_geometric_of_lt_one (r := (1:ℝ)/320)
    (by norm_num) (by norm_num)).mul_right (1/320) using 1
  norm_num

end
end Distinctions.Observer.RallyTransfer
