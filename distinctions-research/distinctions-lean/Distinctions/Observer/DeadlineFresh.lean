module

public import Distinctions.Observer.DeadlineOptimal

@[expose] public section

/-!
# If a missing report never arrives

The next good contact delivers just the current flag. After a loss
the second job uses a fresh discovery code. It need never find out
what the partner did on the first job. For an unknown launch a gap
on the very first edge is free, since neither initial code can toggle.

This gives the same optimum even with two missed edges. The proof
also covers an initial missed edge followed by two later isolated
misses when the launch is unknown. For a third chargeable miss the
restart bound and the general lower bound separate.
-/

namespace Distinctions.Observer.Deadline

def mask (d : Bool) (p : Packet) : Packet :=
  if d then {p with peer := false} else p

/-- All continuations are invariant under deleting the missed flag.
This holds on every packet, even when the packet is unreachable. -/
def Fresh : {ds : List Bool} → Strategy ds → Prop
  | [], _ => True
  | d :: _, .step _ f => (∀ p, f p = f (mask d p)) ∧ ∀ p, Fresh (f p)

def restart (x : Belief) : Local := ⟨code false x,fun _ => code false none⟩

def renewed (d : Bool) (x : Belief) (p : Packet) :=
  if d then toggle (update false none p.finish) p.last
  else toggle (update false x p.start) p.peer

def freshPlan : (ds : List Bool) → Belief → Strategy ds
  | [], _ => .stop
  | d :: ds, z => .step (restart z) fun p => freshPlan ds (renewed d z p)

theorem fresh (ds : List Bool) (z : Belief) : Fresh (freshPlan ds z) := by
  induction ds generalizing z with
  | nil => simp [freshPlan,Fresh]
  | cons d ds ih =>
    rw [freshPlan,Fresh]
    exact ⟨fun _ => by cases d <;> rfl,fun _ => ih _⟩

/-- The initial two-job block needs no restart when the first flag
is known in advance. The mask keeps the inaccessible bit out of the
local continuation even for counterfactual reports. -/
def freshLaunch (d : Bool) (ds : List Bool) : Strategy (d :: ds) :=
  .step (rule .protect none) fun p =>
    freshPlan ds (catchUp d .protect none (mask d p))

theorem launch_fresh (d : Bool) (ds : List Bool) : Fresh (freshLaunch d ds) := by
  rw [freshLaunch,Fresh]
  exact ⟨fun _ => by cases d <;> rfl,fun _ => fresh _ _⟩

theorem restart_cost (d : Bool) (x : Belief) (a : Bool) (u : PairJob) (r t : Bool)
    (h : ready a x) :
    let B := block d (restart x) a u r t
    let z := renewed d x B.packet
    ready (moved a B.packet) z ∧
      B.errors + reserve z ≤ reserve x + (if d then 1 else 0) := by
  let i := useCode (code false x) a u.1
  let y := update false x i.seen
  obtain ⟨hy,hc⟩ : ready a y ∧ i.errors + reserve y ≤ reserve x + 0 :=
    local_cost false x a u.1 h
  cases d
  · obtain ⟨ht,hr⟩ := ready_toggle y a r hy
    simp only [block,renewed,if_false,Bool.false_eq_true,moved,Bool.xor_false]
    refine ⟨ht,?_⟩
    change i.errors + 0 + reserve (toggle y r) ≤ reserve x + 0
    omega
  · let j := useCode (code false none) (a ^^ r) u.2
    let v := update false none j.seen
    obtain ⟨hv,hj⟩ : ready (a ^^ r) v ∧ j.errors + reserve v ≤ 1 + 0 :=
      local_cost false none (a ^^ r) u.2 (by trivial)
    obtain ⟨ht,hr⟩ := ready_toggle v (a ^^ r) t hv
    refine ⟨ht,?_⟩
    change i.errors + j.errors + reserve (toggle v t) ≤ reserve x + 1
    omega

theorem fresh_safe (ds : List Bool) (a b : Bool) (z w : Belief) (i j : ℕ)
    (hz : ready a z) (hw : ready b w)
    (hi : gaps ds + reserve z ≤ i) (hj : gaps ds + reserve w ≤ j) :
    Safe (freshPlan ds z) (freshPlan ds w) a b i j := by
  induction ds generalizing a b z w i j with
  | nil => simp [freshPlan,Safe]
  | cons d ds ih =>
    rw [gaps] at hi hj
    rw [freshPlan,freshPlan,Safe]
    intro u v
    let l := side d (restart z) (restart w) a b u v
    let r := side d (restart w) (restart z) b a v u
    let z' := renewed d z l.packet
    let w' := renewed d w r.packet
    obtain ⟨hl,hk⟩ : ready (moved a l.packet) z' ∧
        l.errors + reserve z' ≤ reserve z + (if d then 1 else 0) :=
      restart_cost d z a u (firstFlag (restart w) b v)
        (visit d (restart w) b v (firstFlag (restart z) a u)).seen.flag hz
    obtain ⟨hr,ht⟩ : ready (moved b r.packet) w' ∧
        r.errors + reserve w' ≤ reserve w + (if d then 1 else 0) :=
      restart_cost d w b v (firstFlag (restart z) a u)
        (visit d (restart z) a u (firstFlag (restart w) b v)).seen.flag hw
    change l.errors ≤ i ∧ r.errors ≤ j ∧
      Safe (freshPlan ds z') (freshPlan ds w') (moved a l.packet)
        (moved b r.packet) (i-l.errors) (j-r.errors)
    exact ⟨by omega,by omega,ih _ _ _ _ _ _ hl hr (by omega) (by omega)⟩

private theorem masked (d a b : Bool) (u v : PairJob) :
    let B := side d (rule .protect none) (rule .protect none) a b u v
    mask d B.packet = B.packet := by
  have h : firstFlag (rule .protect none) b v = false :=
    quiet_flag false none b v.1 (Or.inr rfl)
  cases d <;> simp [mask,side,block,h]

theorem fresh_launch_safe (d : Bool) (ds : List Bool) (a b : Bool) :
    Safe (freshLaunch d ds) (freshLaunch d ds) a b (1 + gaps ds) (1 + gaps ds) := by
  rw [freshLaunch,Safe]
  intro u v
  let l := side d (rule .protect none) (rule .protect none) a b u v
  let r := side d (rule .protect none) (rule .protect none) b a v u
  let z := catchUp d .protect none l.packet
  let w := catchUp d .protect none r.packet
  obtain ⟨hz,hl⟩ : ready (moved a l.packet) z ∧ l.errors + reserve z ≤ 1 :=
    discover d a b u v
  obtain ⟨hw,hr⟩ : ready (moved b r.packet) w ∧ r.errors + reserve w ≤ 1 :=
    discover d b a v u
  dsimp only
  rw [masked d a b u v,masked d b a v u]
  change l.errors ≤ 1 + gaps ds ∧ r.errors ≤ 1 + gaps ds ∧
    Safe (freshPlan ds z) (freshPlan ds w) (moved a l.packet)
      (moved b r.packet) (1 + gaps ds - l.errors) (1 + gaps ds - r.errors)
  exact ⟨by omega,by omega,fresh_safe ds _ _ _ _ _ _ hz hw (by omega) (by omega)⟩

theorem fresh_known (ds : List Bool) (a b : Bool) (h : gaps ds ≤ 2) :
    IsLeast {m : ℕ | ∃ A B : Strategy ds, Fresh A ∧ Fresh B ∧ Safe A B a b m m}
      (cap ds) := by
  constructor
  · have hc : gaps ds ≤ cap ds := by unfold cap; omega
    exact ⟨_,_,fresh ds (some a),fresh ds (some b),fresh_safe ds a b _ _ _ _ rfl rfl hc hc⟩
  · rintro m ⟨A,B,_,_,hm⟩
    exact (known ds a b).2 ⟨A,B,hm⟩

theorem fresh_unknown (d : Bool) (ds : List Bool) (h : gaps ds ≤ 2) :
    IsLeast {m : ℕ | ∃ A B : Strategy (d::ds),
      Fresh A ∧ Fresh B ∧ ∀ a b, Safe A B a b m m} (1 + cap ds) := by
  constructor
  · have hc : cap ds = gaps ds := by unfold cap; omega
    rw [hc]
    exact ⟨_,_,launch_fresh d ds,launch_fresh d ds,fresh_launch_safe d ds⟩
  · rintro m ⟨A,B,_,_,hm⟩
    exact hidden_lower hm

end Distinctions.Observer.Deadline
