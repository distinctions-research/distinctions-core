module

public import Std

@[expose] public section

/-!
# ReturnHome VI, unordered contacts and signed states

An active body carries one nonzero integer. A free body carries zero. A zero
in a chart marks an empty *role*, never evidence that a physical zero is
present. A local rule lists source and target words on the same three bodies.
Eligibility compares multiplicities only. The order of the local rule assigns
outputs to inputs, with no consultation of the chart. The chart audit checks
the positions of every survivor after the rewrite, including both possible
vacancies on the last branch.

All finite equalities below use kernel reduction. There is no generated
transition matrix and no call to an external decision procedure.
-/
namespace ReturnHome.Reservoir

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Word := List Int
abbrev Rule := Word × Word
def neg (w : Word) : Word := w.map (fun x => -x)
def opposite (r : Rule) : Rule := (neg r.1, neg r.2)
def rev (r : Rule) : Rule := (r.2, r.1)
def signs (rs : List Rule) := rs ++ rs.map opposite

def a : Word := [1,-1,2,3,-5]
def b : Word := [1,4,2,-2,6]
def c : Word := [4,-1,5,6,-6]
def d : Word := [4,1,5,-4,3]
def e : Word := [0,-1,-3,6,2]
def f : Word := [0,2,5,6,0]
def primary := [a,b,c,d,e,f]
def charts := primary ++ primary.map neg

def ab : Rule := ([3,-1,-5],[-2,4,6])
def bc : Rule := ([-2,1,2],[5,-6,-1])
def cd : Rule := ([6,-1,-6],[-4,1,3])
def da : Rule := ([-4,4,5],[2,-5,-1])
def ce : Rule := ([4,-6,5],[0,2,-3])
def ef : Rule := ([2,-3,-1],[0,5,2])
def base := [ab,bc,cd,da,ce,ef]
def running := signs (base ++ base.map rev)

/-- Optional irreversible two-meeting preparation. -/
def prep : List Rule := signs [
  ([3,-3,-3],[-1,5,6]), ([1,-3,-3],[-4,1,6]),
  ([3,-3,-6],[-1,2,3]), ([5,-3,-3],[-6,4,5])]
def rules := running ++ prep

def live (w : Word) := w.filter (· != 0)
def fits (w u : Word) : Bool :=
  u.all fun x => x == 0 || decide (u.count x ≤ w.count x)

def allowed (w : Word) (stock : Nat) (r : Rule) : Prop :=
  r ∈ rules ∧ fits w r.1 = true ∧ r.1.count 0 ≤ stock

/-- Saturated stock. The theorem below removes the saturation assumption. -/
def enabled (w : Word) := rules.filter (fun r => fits w r.1)

theorem arity : rules.all (fun r => r.1.length == 3 && r.2.length == 3 &&
    decide (r.1.count 0 ≤ 1) && decide (r.2.count 0 ≤ 1)) = true := by
  decide +kernel

theorem stock_exact (w : Word) (stock : Nat) (r : Rule) :
    allowed w stock r ↔ r ∈ enabled w ∧ (stock ≠ 0 ∨ r.1.count 0 = 0) := by
  simp only [allowed, enabled, List.mem_filter]
  constructor
  · rintro ⟨h, m, k⟩
    exact ⟨⟨h,m⟩, by omega⟩
  · rintro ⟨⟨h,m⟩, k⟩
    have l : r.1.count 0 ≤ 1 := by
      have t := List.all_eq_true.mp arity r h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at t
      exact t.1.2
    exact ⟨h,m, by omega⟩

/-- An arbitrary physical bag, with free bodies counted separately from
empty chart positions. Multiplicities characterize matching on distinct
physical atoms independently of the enumeration of the bag. -/
def physically (atoms : Word) (r : Rule) : Prop :=
  r ∈ rules ∧ ∀ x : Int, r.1.count x ≤ atoms.count x

theorem physical_iff (atoms w : Word) (r : Rule)
    (h : ∀ x : Int, x ≠ 0 → atoms.count x = w.count x) :
    physically atoms r ↔ r ∈ enabled w ∧ (atoms.count 0 ≠ 0 ∨ r.1.count 0 = 0) := by
  rw [← stock_exact]
  constructor
  · rintro ⟨hr, hs⟩
    refine ⟨hr, List.all_eq_true.mpr ?_, hs 0⟩
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    · simpa [hx, ← h x hx] using hs x
  · rintro ⟨hr, hs, hz⟩
    refine ⟨hr, ?_⟩
    intro x
    by_cases hx : x = 0
    · exact hx.symm ▸ hz
    rw [h x hx]
    by_cases hm : x ∈ r.1
    · simpa [hx] using List.all_eq_true.mp hs x hm
    · simp [List.count_eq_zero_of_not_mem hm]

/-- The prescribed list is in the order of the reaction table. -/
def graph : List (Word × List Rule) := [
  (a,[ab,rev da]), (b,[bc,rev ab]), (c,[cd,ce,rev bc]),
  (d,[da,rev cd]), (e,[ef,rev ce]), (f,[rev ef])]
def signedGraph := graph ++ graph.map (fun g => (neg g.1,g.2.map opposite))

theorem no_false_contacts :
    charts.map (fun w => (w,enabled w)) = signedGraph := by decide +kernel

def wgt (x : Int) : Int :=
  let val : Int := match x.natAbs with
    | 1 => -4 | 2 => -6 | 3 => 5 | 4 => -3 | 5 => -1 | 6 => 7 | _ => 0
  if x < 0 then -val else val
def charge (w : Word) : Int := (w.map wgt).sum

theorem conservation :
    running.all (fun r => charge r.1 == charge r.2) = true := by decide +kernel

theorem conserves (r : Rule) (h : r ∈ running) : charge r.1 = charge r.2 :=
  eq_of_beq (List.all_eq_true.mp conservation r h)


/-- Unordered equality including all multiplicities, used also for startup. -/
def same (u v : Word) : Bool :=
  u.length == v.length && u.all (fun x => u.count x == v.count x)
def rot (k : Nat) (w : Word) : Word := w.drop k ++ w.take k
def rotations (w : Word) := (List.range 5).map (fun k => rot k w)
def oriented := charts.flatMap rotations

/-- Each live symbol locates a unique role within the chart. The live bag
picks exactly one chart. Each ordinary rule has distinct inputs and outputs. -/
theorem identifiable :
    (charts.all (fun w => w.length == 5 && decide (live w).Nodup &&
      (charts.filter (fun v => same (live w) (live v))) == [w]) = true) ∧
    (running.all (fun r => decide r.1.Nodup && decide r.2.Nodup) = true) := by
  decide +kernel

/-- Rewrite each active position by the local input-output pairing.
Only the newly active body is assigned a vacant role, represented by h.
Take h = 5 if no free body is required. -/
def rewriteAt (w : Word) (r : Rule) (h : Nat) : Word :=
  w.zipIdx.map fun t =>
    if t.1 == 0 && t.2 != h then 0 else
      ((r.1.zip r.2).lookup t.1).getD t.1

def choices (w : Word) (r : Rule) : List Nat :=
  if r.1.contains 0 then (w.zipIdx.filter (fun t => t.1 == 0)).map Prod.snd
  else [5]

def placements (w : Word) (r : Rule) : List Word :=
  ((choices w r).map (rewriteAt w r)).filter oriented.contains

/-- Exact outputs expressed in the source coordinates, with no relabeling
of survivors. At a split the *description* of the target rotates by one. -/
def targets : List (List Word) :=
  [[b,rot 1 d], [rot 4 c,a], [d,e,rot 1 b], [rot 4 a,c], [f,c], [e]]

theorem survivor_alignment :
    charts.map (fun w => (enabled w).map (placements w)) =
      (targets ++ targets.map (List.map neg)).map (List.map (fun w => [w])) := by
  decide +kernel

/-- More explicitly, only the second of the two holes in f works.
This is a statement about the recovered placement of a newly bound atom.
No physical choice between distinct free atoms affects the recovered role. -/
theorem last_binding :
    (choices f (rev ef)).map (rewriteAt f (rev ef)) =
      [[2,-1,-3,6,0],e] ∧ [2,-1,-3,6,0] ∉ oriented := by decide +kernel

/-- Starting with all tags 2 and nonconstant signs. All four sign counts
are represented. Physical permutations have the same multiset steps. -/
def seeds : List Word := (List.range 4).map fun k =>
  List.replicate (k+1) (3 : Int) ++ List.replicate (4-k) (-3 : Int)
def fire (w : Word) (r : Rule) : Word :=
  r.1.foldl (fun u x => u.erase x) w ++ r.2

/-- Audit the physical balance independently of the position audit. -/
def balances (w : Word) (r : Rule) : Bool :=
  match placements w r with
  | [v] => charts.any fun u =>
      decide (u.Perm v) && decide ((live w ++ live r.2).Perm (live u ++ live r.1))
  | _ => false

theorem balance_check :
    charts.all (fun w => (enabled w).all (balances w)) = true := by decide +kernel

/-- For arbitrary actual input and output bags, a matched contact in the
specified reservoir has exactly one aligned output, itself represented by
a chart up to permutation. The stock may have any size, including zero. -/
theorem closed (atoms products w : Word) (r : Rule)
    (hw : w ∈ charts) (h : ∀ x : Int, x ≠ 0 → atoms.count x = w.count x)
    (hr : physically atoms r)
    (step : ∀ x : Int, atoms.count x + r.2.count x = products.count x + r.1.count x) :
    ∃ v u : Word, placements w r = [v] ∧ u ∈ charts ∧ u.Perm v ∧
      ∀ x : Int, x ≠ 0 → products.count x = u.count x := by
  have hh := (physical_iff atoms w r h).mp hr
  have hb := List.all_eq_true.mp (List.all_eq_true.mp balance_check w hw) r hh.1
  unfold balances at hb
  split at hb
  · rename_i v hv
    obtain ⟨u, hu, ht⟩ := List.any_eq_true.mp hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    refine ⟨v, u, hv, hu, ht.1, ?_⟩
    intro x hx
    have ct := ht.2.count_eq x
    have keep : (x != 0) = true := by simp [hx]
    simp only [live, List.count_append, List.count_filter (p := (· != (0 : Int))) (a := x) keep] at ct
    have st := step x
    rw [h x hx, ct] at st
    exact (Nat.add_right_cancel st).symm
  · contradiction

def clean (atoms : Word) : Prop :=
  ∃ w ∈ charts, ∀ x : Int, x ≠ 0 → atoms.count x = w.count x

def exchange (atoms products : Word) (r : Rule) : Prop :=
  physically atoms r ∧
  ∀ x : Int, atoms.count x + r.2.count x = products.count x + r.1.count x

theorem service_only :
    charts.all (fun w => (enabled w).all running.contains) = true := by
  decide +kernel

theorem safe_exchange {atoms products : Word} {r : Rule}
    (h : clean atoms) (k : exchange atoms products r) :
    clean products ∧ r ∈ running ∧ charge r.1 = charge r.2 := by
  obtain ⟨w, hw, hp⟩ := h
  have he := ((physical_iff atoms w r hp).mp k.1).1
  have hr : r ∈ running := by
    simpa using List.all_eq_true.mp (List.all_eq_true.mp service_only w hw) r he
  obtain ⟨_,u,_,hu,_,hq⟩ := closed atoms products w r hw hp k.1 k.2
  exact ⟨⟨u,hu,hq⟩, hr, conserves r hr⟩

/-- No fairness, clock or chosen order of physical atoms is assumed. -/
inductive Walk : Word → Word → Prop
  | refl (w : Word) : Walk w w
  | next {u v z : Word} {r : Rule} : Walk u v → exchange v z r → Walk u z

theorem invariant {u v : Word} (path : Walk u v) (h : clean u) : clean v := by
  induction path with
  | refl => exact h
  | next _ step ih => exact (safe_exchange ih step).1

theorem neutral : charts.all (fun w => charge w == 0) = true := by decide +kernel
theorem preparation_cost :
    (prep.take 4).map (fun r => charge r.2 - charge r.1) = [15,20,10,0] := by
  decide +kernel

def prepOnly (w : Word) : Bool :=
  !(enabled w).isEmpty && (enabled w).all prep.contains
def twoMeetings (w : Word) : Bool :=
  prepOnly w && (enabled w).all fun r =>
    let y := fire w r
    prepOnly y && (enabled y).all fun s =>
      (charts.take 4 ++ (charts.take 4).map neg).any (same (fire y s))

theorem launch : seeds.all twoMeetings = true := by decide +kernel

#print axioms physical_iff
#print axioms stock_exact
#print axioms no_false_contacts
#print axioms conserves
#print axioms identifiable
#print axioms survivor_alignment
#print axioms last_binding
#print axioms closed
#print axioms safe_exchange
#print axioms invariant
#print axioms neutral
#print axioms preparation_cost
#print axioms launch

end ReturnHome.Reservoir
