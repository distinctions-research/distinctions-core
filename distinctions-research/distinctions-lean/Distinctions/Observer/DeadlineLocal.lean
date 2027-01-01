module

public import Distinctions.Observer.Deadline

@[expose] public section

/-!
# Repair and catch-up at one station

Keep one unit of slack for the first discovery. This unit can be
spent only when a wrong answer resolves the supply, and discoveries
can occur on either job. If the station already knows its supply it
may deliberately use the discovery code to protect the other station.
-/

namespace Distinctions.Observer.Deadline
open Scheduled

abbrev Belief := Option Bool

def ready (a : Bool) : Belief → Prop
  | none => True
  | some b => b = a

instance (a : Bool) (x : Belief) : Decidable (ready a x) := by
  cases x <;> unfold ready <;> infer_instance

def reserve : Belief → ℕ
  | none => 1
  | some _ => 0

def toggle (x : Belief) (q : Bool) := x.map (fun z => z ^^ q)

def code (quiet : Bool) (x : Belief) : Code :=
  if quiet || x.isNone then ⟨fun z => (z,!z), Prod.fst⟩
  else ⟨fun z => (z,z), fun w => if w.1 = w.2 then w.1 else !(x.getD false)⟩

def update (quiet : Bool) (x : Belief) (s : Seen) : Belief :=
  if (quiet || x.isNone) ∧ s.word.1 = s.word.2 then some s.word.1 else x

theorem quiet_flag (quiet : Bool) (x : Belief) (a : Bool) (u : Job)
    (h : quiet = true ∨ x = none) :
    (useCode (code quiet x) a u).seen.flag = false := by
  have he : code quiet x = ⟨fun z => (z,!z), Prod.fst⟩ := by
    rcases h with h|h <;> simp [code,h]
  rw [he]
  rcases u with ⟨z,f⟩
  cases z <;> simp [useCode]

theorem local_cost (q : Bool) (x : Belief) (a : Bool) (u : Job) (hx : ready a x) :
    let r := useCode (code q x) a u
    let y := update q x r.seen
    ready a y ∧ r.errors + reserve y ≤ reserve x + (if q then 1 else 0) := by
  rcases u with ⟨z,f⟩
  cases x with
  | none => cases a <;> cases z <;> cases q <;> cases f <;> decide
  | some b =>
    change b = a at hx
    subst b
    cases a <;> cases z <;> cases q <;> cases f <;> decide

/-- Rebuild the estimate using the actual delayed bit. A discovery on
the second job already incorporates that bit. -/
def restore (x : Belief) (r : Bool) (s : Seen) :=
  if x.isNone then update false none s else toggle x r

theorem guessed (x : Belief) (a g r : Bool) (u : Job) (hx : ready a x) :
    let j := useCode (code false (toggle x g)) (a ^^ r) u
    let y := restore x r j.seen
    ready (a ^^ r) y ∧ j.errors + reserve y ≤ reserve x + (if g = r then 0 else 1) := by
  cases x with
  | none =>
    obtain ⟨h₁,h₂⟩ := local_cost false none (a ^^ r) u (by trivial)
    exact ⟨h₁,h₂.trans (Nat.add_le_add_left (Nat.zero_le _) _)⟩
  | some b =>
    change b = a at hx
    subst b
    refine ⟨rfl,?_⟩
    change (useCode (code false (some (a ^^ g))) (a ^^ r) u).errors + 0 ≤
      0 + (if g = r then 0 else 1)
    by_cases he : g = r
    · subst g
      have hb := (local_cost false (some (a ^^ r)) (a ^^ r) u rfl).2
      simp only [if_true,reduceCtorEq,if_false,reserve] at *
      omega
    · rw [if_neg he]
      unfold useCode
      dsimp only
      split <;> decide

inductive Mode
  | compare (invert : Bool)
  | protect
  | spend
  deriving DecidableEq

def quietMode : Mode → Bool
  | .spend => true
  | _ => false

def prediction (own : Bool) : Mode → Bool
  | .compare invert => own ^^ invert
  | _ => false

def debit (d : Bool) (m : Mode) (own peer : Bool) : ℕ :=
  if d then
    match m with
    | .compare _ => if prediction own m = peer then 0 else 1
    | .protect => 0
    | .spend => 2
  else 0

def rule (m : Mode) (x : Belief) : Local :=
  ⟨code (quietMode m) x,fun i =>
    code false (toggle (update (quietMode m) x i) (prediction i.flag m))⟩

def catchUp (d : Bool) (m : Mode) (x : Belief) (p : Packet) :=
  let y := update (quietMode m) x p.start
  if d then toggle (restore y p.peer p.finish) p.last else toggle y p.peer

theorem ready_toggle (x : Belief) (a q : Bool) (h : ready a x) :
    ready (a ^^ q) (toggle x q) ∧ reserve (toggle x q) = reserve x := by
  cases x with
  | none => exact ⟨trivial,rfl⟩
  | some b =>
    change b = a at h
    subst b
    exact ⟨rfl,rfl⟩

/-- The second loss on a delayed block is charged only to an incorrect
prediction or to the first discovery. A protected station relies on
the peer having emitted zero. -/
theorem service (d : Bool) (m : Mode) (x : Belief) (a : Bool) (u : PairJob) (r t : Bool)
    (hx : ready a x) (hp : m = .protect → r = false) (hs : d = false → m ≠ .spend) :
    let B := block d (rule m x) a u r t
    let y := catchUp d m x B.packet
    ready (moved a B.packet) y ∧
      B.errors + reserve y ≤ reserve x + debit d m (firstFlag (rule m x) a u) r := by
  let i := useCode (code (quietMode m) x) a u.1
  let y := update (quietMode m) x i.seen
  obtain ⟨hy,hc⟩ : ready a y ∧ i.errors + reserve y ≤
      reserve x + (if quietMode m then 1 else 0) := local_cost _ _ _ _ hx
  cases d
  · obtain ⟨ht,hr⟩ := ready_toggle y a r hy
    have hq : quietMode m = false := by
      cases m with
      | spend => exact (hs rfl rfl).elim
      | _ => rfl
    simp only [block,catchUp,if_false,Bool.false_eq_true,moved,Bool.xor_false]
    refine ⟨ht,?_⟩
    change i.errors + 0 + reserve (toggle y r) ≤ reserve x + debit false m i.seen.flag r
    rw [hr]
    simp only [debit,hq,if_false,Bool.false_eq_true] at hc ⊢
    omega
  · let g := prediction i.seen.flag m
    let j := useCode (code false (toggle y g)) (a ^^ r) u.2
    let z := restore y r j.seen
    obtain ⟨hz,hd⟩ : ready (a ^^ r) z ∧ j.errors + reserve z ≤
      reserve y + (if g = r then 0 else 1) := guessed y a g r u.2 hy
    obtain ⟨ht,hr⟩ := ready_toggle z (a ^^ r) t hz
    refine ⟨ht,?_⟩
    change i.errors + j.errors + reserve (toggle z t) ≤ reserve x + debit true m i.seen.flag r
    rw [hr]
    have he : (if quietMode m then 1 else 0) + (if g = r then 0 else 1) ≤
        debit true m i.seen.flag r := by
      unfold g
      cases m with
      | compare inv => simp [debit,quietMode]
      | protect => simp [debit,quietMode,prediction,hp rfl]
      | spend => simp [debit,quietMode,prediction]; split <;> decide
    omega

end Distinctions.Observer.Deadline
