module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-!
Recursion C16. A deterministic occupied exchange of arbitrary ports and payloads.
The port argument is independent of any graph or geometry.
-/
namespace Distinctions.Recursion.C16.Exchange
section Ports

variable {P : Type*}

/-- At least four ports, also usable on infinite types. -/
def Spare (P : Type*) : Prop := ∀ a b c : P, ∃ d : P, d ≠ a ∧ d ≠ b ∧ d ≠ c

theorem spare_of_four [Fintype P] (four : 4 ≤ Fintype.card P) : Spare P := by
  classical
  intro a b c
  by_contra h
  have sub : (Finset.univ : Finset P) ⊆ {a,b,c} := by
    intro x _
    by_contra h'
    have ne : x ≠ a ∧ x ≠ b ∧ x ≠ c := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using h'
    exact h ⟨x,ne⟩
  have le := (Finset.card_le_card sub).trans Finset.card_le_three
  rw [Finset.card_univ] at le
  exact (Nat.not_succ_le_self 3) (four.trans le)

/-- r p q is the new request when arriving along p and displacing q. -/
def Anonymous (r : P → P → P) : Prop :=
  ∀ (f : Equiv.Perm P) (p q : P), r (f p) (f q) = f (r p q)

/-- Even a noninvertible anonymous writer can only reuse an input label. -/
theorem supported {r : P → P → P} (spare : Spare P) (anon : Anonymous r) (p q : P) :
    r p q = p ∨ r p q = q := by
  classical
  by_contra h
  obtain ⟨ha,hb⟩ := not_or.mp h
  obtain ⟨z,hp,hq,hr⟩ := spare p q (r p q)
  have he := anon (Equiv.swap (r p q) z) p q
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) hp.symm,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) hq.symm,
      Equiv.swap_apply_left] at he
  exact hr he.symm

/-- Reversibility of the entire port map, without a separate history slot. -/
theorem forced_return {r : P → P → P} (spare : Spare P) (anon : Anonymous r)
    (inj : Function.Injective (fun t : P × P => (t.2, r t.1 t.2))) (p q : P) :
    r p q = p := by
  rcases supported spare anon p q with hp | hq
  · exact hp
  have fixed : r q q = q := (supported spare anon q q).elim id id
  have eq : (p,q) = (q,q) := inj (Prod.ext rfl (hq.trans fixed.symm))
  exact hq.trans (congrArg Prod.fst eq).symm

theorem forced_return_finite [Fintype P] {r : P → P → P} (four : 4 ≤ Fintype.card P)
    (anon : Anonymous r)
    (inj : Function.Injective (fun t : P × P => (t.2, r t.1 t.2))) :
    r = (fun p _ => p) := by
  funext p q
  exact forced_return (spare_of_four four) anon inj p q

end Ports

section Movement
open Function

structure World (V J : Type*) where
  atSite : V
  cameFrom : V
  flight : J
  seats : V → V × J

variable {V J : Type*} [DecidableEq V]

/-- No comparison of the jobs themselves is used. -/
def step (w : World V J) : World V J :=
  ⟨(w.seats w.atSite).1, w.atSite, (w.seats w.atSite).2,
    update w.seats w.atSite (w.cameFrom, w.flight)⟩

def back (w : World V J) : World V J :=
  ⟨w.cameFrom, (w.seats w.cameFrom).1, (w.seats w.cameFrom).2,
    update w.seats w.cameFrom (w.atSite, w.flight)⟩

theorem back_step (w : World V J) : back (step w) = w := by
  simp [back, step, update_idem, update_eq_self]

theorem step_back (w : World V J) : step (back w) = w := by
  simp [back, step, update_idem, update_eq_self]

def motion : Equiv.Perm (World V J) := ⟨step, back, back_step, step_back⟩

/-- Every used edge is still legal after the exchange. -/
def Legal (g : V → V → Prop) (w : World V J) : Prop :=
  g w.atSite w.cameFrom ∧ ∀ x, g x (w.seats x).1

theorem legal_step {g : V → V → Prop} (rev : ∀ a b, g a b → g b a)
    {w : World V J} (h : Legal g w) : Legal g (step w) := by
  refine ⟨rev _ _ (h.2 _), ?_⟩
  intro x
  by_cases eq : x = w.atSite
  · subst x; simpa only [step,update_self] using h.1
  · simpa only [step,update_of_ne eq] using h.2 x


/-- Arbitrary symmetric predicates of jobs and their unordered contacts. -/
def Tracks (R : V → V → J → Prop) (w : World V J) : Prop :=
  R w.atSite w.cameFrom w.flight ∧ ∀ x, R x (w.seats x).1 (w.seats x).2

theorem tracks_step {R : V → V → J → Prop}
    (rev : ∀ a b j, R a b j → R b a j)
    (w : World V J) : Tracks R (step w) ↔ Tracks R w := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [step, update_self] using h.2 w.atSite
    intro x
    by_cases eq : x = w.atSite
    · subst x; exact rev _ _ _ h.1
    · simpa only [step, update_of_ne eq] using h.2 x
  · intro h
    refine ⟨rev _ _ _ (h.2 _), ?_⟩
    intro x
    by_cases eq : x = w.atSite
    · subst x; simpa only [step, update_self] using h.1
    · simpa only [step, update_of_ne eq] using h.2 x

/-- A possible service region, recognized directly on one snapshot. -/
def ClosedOn (S : Set V) (w : World V J) : Prop :=
  w.atSite ∈ S ∧ w.cameFrom ∈ S ∧ ∀ x ∈ S, (w.seats x).1 ∈ S

theorem closed_step {S : Set V} {w : World V J} (h : ClosedOn S w) :
    ClosedOn S (step w) := by
  refine ⟨h.2.2 _ h.1, h.1, ?_⟩
  intro x hx
  by_cases eq : x = w.atSite
  · subst x; simpa only [step,update_self] using h.2.1
  · simpa only [step,update_of_ne eq] using h.2.2 x hx

/-- The exterior stays untouched and no job can enter across a closed cut. -/
theorem state_bound {S : Set V} {w : World V J} (h : ClosedOn S w)
    (n : ℕ) :
    ClosedOn S (step^[n] w) ∧
    (∀ x ∉ S, (step^[n] w).seats x = w.seats x) ∧
    (let A := insert w.flight ((fun x => (w.seats x).2) '' S)
     (step^[n] w).flight ∈ A ∧ ∀ x ∈ S, ((step^[n] w).seats x).2 ∈ A) := by
  induction n with
  | zero =>
    exact ⟨h,fun _ _ => rfl,Set.mem_insert _ _,
      fun x hx => Set.mem_insert_of_mem _ ⟨x,hx,rfl⟩⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    refine ⟨closed_step ih.1, ?_, ih.2.2.2 _ ih.1.1, ?_⟩
    · intro x hx
      have hn : x ≠ (step^[n] w).atSite := fun eq => hx (eq.symm ▸ ih.1.1)
      simpa only [step,update_of_ne hn] using ih.2.1 x hx
    · intro x hx
      by_cases eq : x = (step^[n] w).atSite
      · subst x; simpa only [step,update_self] using ih.2.2.1
      · simpa only [step,update_of_ne eq] using ih.2.2.2 x hx

/-- There is a finite closed service region. Ambient sites and jobs may be infinite. -/
def Bounded (w : World V J) : Prop := ∃ S : Set V, S.Finite ∧ ClosedOn S w

def Returns (w : World V J) : Prop := ∃ n : ℕ, 0 < n ∧ step^[n] w = w

omit [DecidableEq V] in
theorem world_ext {v w : World V J}
    (p : v.atSite = w.atSite) (q : v.cameFrom = w.cameFrom)
    (j : v.flight = w.flight) (r : v.seats = w.seats) : v = w := by
  cases v; cases w; cases p; cases q; cases j; cases r; rfl

theorem returns_of_bounded {w : World V J} (h : Bounded w) : Returns w := by
  obtain ⟨S,hfin,hs⟩ := h
  let A : Set J := insert w.flight ((fun x => (w.seats x).2) '' S)
  have afin : A.Finite := (hfin.image _).insert _
  let := hfin.fintype
  let := afin.fintype
  let f : ℕ → S × S × A × (S → S × A) := fun n =>
    let b := state_bound hs n
    let y := step^[n] w
    (⟨y.atSite,b.1.1⟩, ⟨y.cameFrom,b.1.2.1⟩, ⟨y.flight,b.2.2.1⟩,
       fun x => (⟨(y.seats x).1,b.1.2.2 _ x.2⟩, ⟨(y.seats x).2,b.2.2.2 _ x.2⟩))
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have same : step^[i] w = step^[j] w := by
    have e1 : (step^[i] w).atSite = (step^[j] w).atSite := congrArg (fun v => v.1.val) he
    have e2 : (step^[i] w).cameFrom = (step^[j] w).cameFrom :=
      congrArg (fun v => v.2.1.val) he
    have e3 : (step^[i] w).flight = (step^[j] w).flight :=
      congrArg (fun v => v.2.2.1.val) he
    have e4 : (step^[i] w).seats = (step^[j] w).seats := by
      funext x
      by_cases hx : x ∈ S
      · exact Prod.ext (congrArg (fun v => (v.2.2.2 ⟨x,hx⟩).1.val) he)
          (congrArg (fun v => (v.2.2.2 ⟨x,hx⟩).2.val) he)
      · exact ((state_bound hs i).2.1 x hx).trans ((state_bound hs j).2.1 x hx).symm
    exact world_ext e1 e2 e3 e4
  have go : ∀ x y : ℕ, x < y → step^[x] w = step^[y] w → Returns w := by
    intro x y hlt eq
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [Nat.add_assoc,iterate_add_apply] at eq
    have inj : Injective (step (V := V) (J := J)) := motion.injective
    exact ⟨k+1,Nat.succ_pos _, ((inj.iterate x) eq).symm⟩
  exact (lt_or_gt_of_ne hne).elim (fun hlt => go i j hlt same) (fun hlt => go j i hlt same.symm)


/-- The region of actual service is read from the trajectory, without a proposed boundary. -/
def Reach (w : World V J) : Set V := Set.range (fun n : ℕ => (step^[n] w).atSite)

theorem reach_subset {S : Set V} {w : World V J} (h : ClosedOn S w) : Reach w ⊆ S := by
  rintro x ⟨n,rfl⟩
  exact (state_bound h n).1.1

/-- The original destination of every visited vertex is visited.
    If the destination were never visited, the original seat could never have fired. -/
theorem follow_initial {w : World V J} {x : V} (hx : x ∈ Reach w) :
    (w.seats x).1 ∈ Reach w := by
  by_contra miss
  have silent : ∀ n : ℕ, (step^[n] w).seats x = w.seats x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn : x ≠ (step^[n] w).atSite := by
        intro e
        apply miss
        refine ⟨n+1, ?_⟩
        change (step^[n.succ] w).atSite = _
        rw [iterate_succ_apply']
        change ((step^[n] w).seats (step^[n] w).atSite).1 = _
        rw [← e, ih]
      rw [iterate_succ_apply']
      simpa only [step, update_of_ne hn] using ih
  obtain ⟨n,e⟩ := hx
  refine miss ⟨n+1, ?_⟩
  change (step^[n.succ] w).atSite = _
  rw [iterate_succ_apply']
  change ((step^[n] w).seats (step^[n] w).atSite).1 = _
  change (step^[n] w).atSite = x at e
  rw [e, silent]

theorem closed_reach {w : World V J} (h : Returns w) : ClosedOn (Reach w) w := by
  obtain ⟨k,hk,period⟩ := h
  refine ⟨⟨0,rfl⟩, ?_, fun _ hx => follow_initial hx⟩
  cases k with
  | zero => exact (Nat.lt_irrefl _ hk).elim
  | succ n =>
    rw [iterate_succ_apply'] at period
    exact ⟨n,congrArg World.cameFrom period⟩

theorem finite_reach {w : World V J} (h : Returns w) : (Reach w).Finite := by
  obtain ⟨k,hk,period⟩ := h
  let f : Fin k → V := fun n => (step^[n.val] w).atSite
  apply (Set.finite_univ.image f).subset
  rintro x ⟨n,rfl⟩
  refine ⟨⟨n % k,Nat.mod_lt _ hk⟩,Set.mem_univ _, ?_⟩
  have red : step^[n % k] w = step^[n] w := by
    conv => rhs; rw [← Nat.mod_add_div n k, iterate_add_apply, iterate_mul]
    rw [iterate_fixed period]
  exact congrArg World.atSite red

theorem returns_iff_bounded (w : World V J) : Returns w ↔ Bounded w :=
  ⟨fun h => ⟨Reach w,finite_reach h,closed_reach h⟩,returns_of_bounded⟩

/-- The executed boundary equals the least static closed region. -/
theorem least_region {w : World V J} (h : Bounded w) (x : V) :
    x ∈ Reach w ↔ ∀ S : Set V, ClosedOn S w → x ∈ S := by
  exact ⟨fun hx _ hs => reach_subset hs hx,
    fun hall => hall (Reach w) (closed_reach (returns_of_bounded h))⟩


theorem reach_suffix (w : World V J) (n : ℕ) : Reach (step^[n] w) ⊆ Reach w := by
  rintro x ⟨m,rfl⟩
  exact ⟨m+n, congrArg World.atSite (iterate_add_apply step m n w)⟩

/-- Finiteness of the observed footprint already suffices. In a finite footprint
    some site fires twice. Just after its first firing the previous port belongs
    to the reachable suffix. That suffix is closed, and injectivity removes
    the initial transient. -/
theorem returns_of_finite_reach {w : World V J} (h : (Reach w).Finite) : Returns w := by
  let f : ℕ → Reach w := fun n => ⟨(step^[n] w).atSite, n, rfl⟩
  let := h.fintype
  obtain ⟨i,j,hne,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have go : ∀ a b : ℕ, a < b → f a = f b → Returns w := by
    intro a b hlt eq
    let y := step^[a+1] w
    have hp : y.cameFrom ∈ Reach y := by
      have e1 : (step^[b] w).atSite = (step^[a] w).atSite :=
        congrArg Subtype.val eq.symm
      refine ⟨b-(a+1), ?_⟩
      change (step^[b-(a+1)] (step^[a+1] w)).atSite = (step^[a.succ] w).cameFrom
      rw [← iterate_add_apply, Nat.sub_add_cancel hlt, e1]
      conv => rhs; rw [iterate_succ_apply']
      rfl
    have small : (Reach y).Finite := h.subset (reach_suffix w (a+1))
    have bound : Bounded y := ⟨Reach y,small,⟨0,rfl⟩,hp,fun _ hx => follow_initial hx⟩
    obtain ⟨k,hk,per⟩ := returns_of_bounded bound
    refine ⟨k,hk,?_⟩
    have inj : Injective (step (V := V) (J := J)) := motion.injective
    apply inj.iterate (a+1)
    rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply]
    exact per
  exact (lt_or_gt_of_ne hne).elim (fun hlt => go i j hlt e) (fun hlt => go j i hlt e.symm)

theorem returns_iff_finite_reach (w : World V J) : Returns w ↔ (Reach w).Finite :=
  ⟨finite_reach,returns_of_finite_reach⟩

end Movement

#print axioms spare_of_four
#print axioms supported
#print axioms forced_return
#print axioms forced_return_finite
#print axioms back_step
#print axioms step_back
#print axioms legal_step
#print axioms tracks_step
#print axioms closed_step
#print axioms state_bound
#print axioms returns_of_bounded
#print axioms reach_subset
#print axioms follow_initial
#print axioms closed_reach
#print axioms finite_reach
#print axioms returns_iff_bounded
#print axioms least_region
#print axioms reach_suffix
#print axioms returns_of_finite_reach
#print axioms returns_iff_finite_reach

end Distinctions.Recursion.C16.Exchange
