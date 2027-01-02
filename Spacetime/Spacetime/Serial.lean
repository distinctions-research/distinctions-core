module

public import Std

@[expose] public section

/-!
# Serial control for the bounded turnover protocol

The first five physical positions in each representative are the original
bodies. Five recruits are listed in order of first use along the current
branch. At each forward handoff the first unused blank is chosen to obtain a
canonical representative. Any other unused blank gives the same state after
permuting blank identities. No position enters any reaction guard.

No numerical amplitudes or dynamical probabilities are assumed here.
-/

namespace ReturnHome.Serial
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

inductive Status where | O | T | N | F deriving DecidableEq, Repr
open Status
inductive Atom where
  | A (x : Int) (k : Status)
  | R (i : Nat)
  | Z
  deriving DecidableEq, Repr
open Atom
abbrev State := List Atom
abbrev Tag := Nat × Bool
structure Rule where
  tag : Tag
  src : State
  dst : State
  deriving DecidableEq, Repr

def inv (r : Rule) : Rule := ⟨(r.tag.1,!r.tag.2),r.dst,r.src⟩
def mirror : Atom → Atom
  | A x k => A (-x) k
  | a => a
def neg (r : Rule) : Rule := ⟨r.tag,r.src.map mirror,r.dst.map mirror⟩

/-- All possible allowed cohorts. F can occupy any subset of the new triple.
We impose no global limit on the number of F atoms in local rule generation. -/
def cohorts : List (List Status) := [O,O,O] ::
  [N,F].flatMap fun i => [N,F].flatMap fun j => [N,F].map fun k => [i,j,k]

def service (i : Nat) (src dst : List Int) : List Rule :=
  cohorts.map fun c => ⟨(i,false), List.zipWith A src c, List.zipWith A dst c⟩

def hand (i : Nat) (x w : Int) : Rule :=
  ⟨(4+i,false), [A x O,Z,A w (if i == 0 then O else T)],
    [R i,A x (if i == 4 then F else T),A w (if i == 0 then O else N)]⟩

def base : List Rule :=
  service 3 [-4,4,5] [2,-5,-1] ++
  service 0 [3,-1,-5] [-2,4,6] ++
  service 1 [-2,1,2] [5,-6,-1] ++
  [hand 0 (-1) 6, hand 1 6 (-1), hand 2 5 6, hand 3 4 5, hand 4 (-6) 4]

def signed := base ++ base.map neg
def rules := signed ++ signed.map inv

def reps : List State := [
  [A 4 O, A 1 O, A 5 O, A (-4) O, A 3 O, Z, Z, Z, Z, Z],
  [A (-5) O, A 1 O, A (-1) O, A 2 O, A 3 O, Z, Z, Z, Z, Z],
  [A 6 O, A 1 O, A 4 O, A 2 O, A (-2) O, Z, Z, Z, Z, Z],
  [A 6 O, A (-6) O, A 4 O, A (-1) O, A 5 O, Z, Z, Z, Z, Z],
  [A 6 O, A (-6) O, A 4 O, R 0, A 5 O, A (-1) T, Z, Z, Z, Z],
  [R 1, A (-6) O, A 4 O, R 0, A 5 O, A (-1) N, A 6 T, Z, Z, Z],
  [R 1, A (-6) O, A 4 O, R 0, R 2, A (-1) N, A 6 N, A 5 T, Z, Z],
  [R 1, A (-6) O, R 3, R 0, R 2, A (-1) N, A 6 N, A 5 N, A 4 T, Z],
  [R 1, R 4, R 3, R 0, R 2, A (-1) N, A 6 N, A 5 N, A 4 N, A (-6) F],
  [R 1, R 4, R 3, R 0, R 2, A 2 N, A 6 N, A (-2) N, A 4 N, A 1 F],
  [R 1, R 4, R 3, R 0, R 2, A 2 N, A (-5) N, A 3 N, A (-1) N, A 1 F],
  [R 1, R 4, R 3, R 0, R 2, A (-4) N, A 4 N, A 3 N, A 5 N, A 1 F]]
def lines := [reps,reps.map (List.map mirror)]
def states := lines.flatten

/-- Ignore the stock limit first, including at states with zero blanks.
This checks for extra forward channels when excess blanks are present. -/
def matchesAll (s : State) (r : Rule) : Bool :=
  r.src.all fun a => a == Z || s.contains a
def enabled (s : State) := rules.filter (matchesAll s)

def fire (s : State) (r : Rule) : State :=
  s.zipIdx.map fun t =>
    if t.1 == Z && t.2 != s.idxOf Z then Z
    else ((r.src.zip r.dst).lookup t.1).getD t.1

theorem triples : rules.length = 128 ∧
    rules.all (fun r => r.src.length == 3 && r.dst.length == 3 &&
      decide r.src.Nodup && decide r.dst.Nodup) = true := by decide +kernel

def path : List Tag :=
  [(3,false),(0,false),(1,false),(4,false),(5,false),(6,false),(7,false),
   (8,false),(1,true),(0,true),(3,true)]

def expected (w : List State) (j : Nat) : List (Tag × State) :=
  (if j == 0 then [] else [((path[j-1]!.1,!path[j-1]!.2),w[j-1]!)]) ++
  (if j == 11 then [] else [(path[j]!,w[j+1]!)])

def checkLayer (w : List State) (j : Nat) : Bool :=
  let s := w[j]!
  decide (((enabled s).map fun r => (r.tag,fire s r)).Perm (expected w j))

theorem exact_paths : lines.all (fun w => w.length == 12 &&
    (List.range 12).all (checkLayer w)) = true := by decide +kernel


def marked : Atom → Bool | R _ => true | _ => false
def flagged : Atom → Bool | A _ F => true | _ => false
def original : Atom → Bool | A _ O => true | _ => false
def active : Atom → Bool | A _ _ => true | _ => false

def certificates (s : State) : Bool :=
  s.length == 10 && decide (s.filter (· != Z)).Nodup &&
  (s.take 5).all (fun a => original a || marked a) &&
  (s.drop 5).all (fun a => a == Z || (active a && !original a)) &&
  (s.filter active).length == 5 &&
  (s.filter marked).length == (s.filter (fun a => active a && !original a)).length &&
  ((s.any flagged) == (s.take 5).all marked) &&
  ((s.any flagged) == !(s.any original)) &&
  decide ((s.filter flagged).length ≤ 1)

theorem flag_certificate : states.all certificates = true ∧
    lines.all (fun line => (line.map (fun s => s.any flagged)) ==
      (List.replicate 8 false ++ List.replicate 4 true)) = true := by
  decide +kernel

/-- A match never requires two bodies in the same input state by triples. -/
def eligible (u : State) (r : Rule) : Prop := r ∈ rules ∧ ∀ a ∈ r.src, a ∈ u
def describes (s u : State) (extra : Nat) := u.Perm (s ++ List.replicate extra Z)

theorem supported : states.all (fun s => (enabled s).all fun r =>
    r.src.all s.contains && states.contains (fire s r) &&
    decide ((s ++ r.dst).Perm (fire s r ++ r.src))) = true := by decide +kernel

theorem actual (u s : State) (r : Rule) (extra : Nat)
    (h : describes s u extra) (hs : s ∈ states) :
    eligible u r ↔ r ∈ enabled s := by
  unfold describes at h
  constructor
  · rintro ⟨hr, ha⟩
    refine List.mem_filter.mpr ⟨hr, List.all_eq_true.mpr ?_⟩
    intro x hx
    have t := h.mem_iff.mp (ha x hx)
    rcases List.mem_append.mp t with hm | hm
    · simp [hm]
    · have he := (List.mem_replicate.mp hm).2
      simp [← he]
  · intro hr
    have t := List.all_eq_true.mp (List.all_eq_true.mp supported s hs) r hr
    simp only [Bool.and_eq_true] at t
    refine ⟨(List.mem_filter.mp hr).1, fun x hx => h.mem_iff.mpr ?_⟩
    exact List.mem_append.mpr (Or.inl (by simpa using List.all_eq_true.mp t.1.1 x hx))

theorem closed (u v s : State) (r : Rule) (extra : Nat)
    (h : describes s u extra) (hs : s ∈ states)
    (hr : eligible u r) (step : (u ++ r.dst).Perm (v ++ r.src)) :
    fire s r ∈ states ∧ describes (fire s r) v extra := by
  have he := (actual u s r extra h hs).mp hr
  have ht := List.all_eq_true.mp (List.all_eq_true.mp supported s hs) r he
  simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at ht
  refine ⟨ht.1.2, List.perm_iff_count.mpr ?_⟩
  intro x
  unfold describes at h
  have h₁ := h.count_eq x
  have h₂ := ht.2.count_eq x
  have h₃ := step.count_eq x
  simp only [List.count_append] at h₁ h₂ h₃ ⊢
  omega


theorem count_check : states.all (fun s =>
    (s.filter flagged).length == (if (s.filter marked).length == 5 then 1 else 0) &&
    s.count Z + (s.filter marked).length == 5 &&
    (enabled s).all fun r => r.src.all fun x => x == Z || s.count x == 1) = true := by
  decide +kernel

/-- In any physical realization, one flag exactly at five retirements.
Each nonblank reactant is unique. A contact consuming a blank has precisely
5 + extra minus the number already retired choices for its blank input. -/
theorem counts (u s : State) (extra : Nat)
    (h : describes s u extra) (hs : s ∈ states) :
    (u.filter flagged).length = (if (u.filter marked).length = 5 then 1 else 0) ∧
    u.count Z + (u.filter marked).length = 5 + extra ∧
    ∀ r, eligible u r → ∀ x ∈ r.src, x ≠ Z → u.count x = 1 := by
  have t := List.all_eq_true.mp count_check s hs
  simp only [Bool.and_eq_true, beq_iff_eq] at t
  have hm : (u.filter marked).length = (s.filter marked).length := by
    simpa [List.filter_replicate, marked] using (List.Perm.filter marked h).length_eq
  have hf : (u.filter flagged).length = (s.filter flagged).length := by
    simpa [List.filter_replicate, flagged] using (List.Perm.filter flagged h).length_eq
  refine ⟨by rw [hm, hf, t.1.1], ?_, ?_⟩
  · have hz := List.Perm.count_eq h Z
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte] at hz
    omega
  · intro r hr x hx hxz
    have he := (actual u s r extra h hs).mp hr
    have hx' := List.all_eq_true.mp (List.all_eq_true.mp t.2 r he) x hx
    rw [List.Perm.count_eq h x]
    simpa [List.count_replicate,hxz,Ne.symm hxz] using hx'

/-- Integer normalizations only. No theorem on Hamiltonian evolution
or on the analytic origin of the time average is asserted. -/
def fac : Nat → Nat | 0 => 1 | n+1 => (n+1) * fac n
def choose (n k : Nat) := fac n / (fac k * fac (n-k))
def numerator (j : Nat) := choose (2*j) j * choose (22-2*j) (11-j)
theorem scalar_checks :
    (List.range 11).all (fun j =>
      (j+1) * choose 11 (j+1) == (11-j) * choose 11 j) = true ∧
    ([8,9,10,11].map numerator).sum * 2048 = 793 * 4^11 ∧
    numerator 11 * 524288 = 88179 * 4^11 := by decide +kernel


/-- Old active and retired are the two possible classes of original bodies.
The external ownership interpretation is justified by checking every
individual input-output pair of every rule, including inverses. -/
def old (a : Atom) := original a || marked a
theorem ownership :
    rules.all (fun r => r.src.map old == r.dst.map old) = true := by decide +kernel
theorem ownership_preserved (r : Rule) (h : r ∈ rules) :
    r.src.map old = r.dst.map old := eq_of_beq (List.all_eq_true.mp ownership r h)

inductive Walk : State → State → Prop
  | refl (u : State) : Walk u u
  | step {u v w : State} {r : Rule} : Walk u v → eligible v r →
      (v ++ r.dst).Perm (w ++ r.src) → Walk u w

theorem all_histories {u v s : State} {extra : Nat}
    (hs : s ∈ states) (h : describes s u extra) (path' : Walk u v) :
    ∃ t ∈ states, describes t v extra := by
  induction path' with
  | refl => exact ⟨s,hs,h⟩
  | step _ hr hstep ih =>
    obtain ⟨t,ht,hd⟩ := ih
    exact ⟨_,closed _ _ _ _ _ hd ht hr hstep⟩

#print axioms triples
#print axioms exact_paths
#print axioms flag_certificate
#print axioms actual
#print axioms closed
#print axioms counts
#print axioms scalar_checks
#print axioms ownership_preserved
#print axioms all_histories
end ReturnHome.Serial
