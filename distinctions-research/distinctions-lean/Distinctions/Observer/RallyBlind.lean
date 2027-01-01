module

public import Distinctions.Observer.RallySize

@[expose] public section

/-!
# One ring launch before the experimenter chooses

A reversible update can replay one fixed run from a smaller ring by copying
its middle. That construction can depend on the run. If the placement and
cells must be fixed before the controller is initialized, the full launch
cone is necessary. Even a fair choice between two shift schedules suffices
to expose every shorter ring with an advantage over guessing.
-/

namespace Distinctions.Observer.RallyTwin

variable {w r T n : Nat}

/-- One placement and one set of cells for every initial controller state. -/
def Blind (w r T n : Nat) : Prop :=
  ∀ (A Q : Type) (p : Protocol A Q r w), LocalInverse p r →
    ∀ f, ∃ (pos : 0 < n) (m : Nat) (z : Fin n → A),
      ∀ q, p.diary (q,f) T = p.ringDiary pos m (q,z) T

namespace Probe

abbrev Tape (r : Nat) := Offset r × Option Bool

/-- Use the selected offset once and then move at full speed on that side. -/
def shift (q : Tape r) : Offset r :=
  if q.2 = some true then q.1 else Sweep.speed q.1

def scan (r w : Nat) : Protocol Bool (Tape r) r w where
  choose q _ := (q.1, some q.2.isNone)
  update q near := near (shift q)

def inverse (r w : Nat) : LocalInverse (scan r w) r where
  back q near := near (Odd.orient true (shift q))
  undo q f := by
    funext x
    change f (x + (Odd.orient true (shift q)).val + (shift q).val) = f x
    simp only [Odd.orient, if_true]
    congr 1
    omega
  redo q f := by
    funext x
    change f (x + (shift q).val + (Odd.orient true (shift q)).val) = f x
    simp only [Odd.orient, if_true]
    congr 1
    omega

def run (w : Nat) (d : Offset r) (f : Int → Bool) (t : Nat) :=
  (scan r w).run ((d,none),f) t

theorem clock (w : Nat) (d : Offset r) (f : Int → Bool) (t : Nat) :
    (run w d f (t+1)).1 = (d, some (decide (t = 0))) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((run w d f (t+1)).1.1, some (run w d f (t+1)).1.2.isNone) = _
    rw [ih]
    rfl

theorem travel (w : Nat) (d : Offset r) (f : Int → Bool) (t : Nat) (x : Int) :
    (run w d f (t+1)).2 x = f (x + d.val + t * (Sweep.speed d).val) := by
  induction t generalizing x with
  | zero =>
    change f (x + d.val) = _
    simp
  | succ t ih =>
    change (run w d f (t+1)).2 (x + (shift (run w d f (t+2)).1).val) = _
    rw [clock w d f (t+1), ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    change f (x + (Sweep.speed d).val + d.val + ↑t * (Sweep.speed d).val) = _
    congr 1
    omega

/-- A plan chooses its tape, date and window coordinate before seeing any cells. -/
structure Plan (w r T : Nat) where
  d : Offset r
  date : Fin (T+1)
  site : Fin w

def Plan.start (p : Plan w r T) : Tape r := (p.d,none)

abbrev Diary (w r T : Nat) := Fin (T+1) → Tape r × (Fin w → Bool)

def Plan.read (p : Plan w r T) (h : Diary w r T) : Bool := (h p.date).2 p.site

def Plan.locates (p : Plan w r T) (x : Int) : Prop :=
  ∀ f, p.read ((scan r w).diary (p.start,f) T) = f x

/-- Every bit in the cone can be queried by some plan. The plan depends
only on the coordinate. At radius zero only the initial window is needed. -/
theorem locate (hw : 0 < w) (x : Int)
    (lo : -((T*r : Nat) : Int) ≤ x) (hi : x < (w : Int) + ↑(T*r)) :
    ∃ p : Plan w r T, p.locates x := by
  have via (d : Offset r) (t : Nat) (ht : t < T) (i : Fin w)
      (target : (i.val : Int) + d.val + t * (Sweep.speed d).val = x) :
      ∃ p : Plan w r T, p.locates x := by
    refine ⟨⟨d,⟨t+1,by omega⟩,i⟩,fun f => ?_⟩
    change (run w d f (t+1)).2 i.val = f x
    rw [travel,target]
  by_cases left : x < 0
  · obtain ⟨t,ht,j,eq⟩ := Odd.lane (T := T) (r := r) (a := (-x-1).toNat) (by omega)
    let d := Odd.ray false j
    have neg : (Sweep.speed d).val = -(r : Int) := by
      simp only [Sweep.speed,if_pos (show d.val < 0 by simp [d,Odd.ray])]
    apply via d t ht ⟨0,hw⟩
    rw [neg,Int.mul_neg,← Int.natCast_mul]
    simp only [d,Odd.ray,Bool.false_eq_true,if_false]
    omega
  by_cases right : (w : Int) ≤ x
  · obtain ⟨t,ht,j,eq⟩ := Odd.lane (T := T) (r := r) (a := (x-w).toNat) (by omega)
    let d := Odd.ray true j
    have pos : (Sweep.speed d).val = r := by
      simp only [Sweep.speed,if_neg (show ¬ d.val < 0 by simp [d,Odd.ray]; omega)]
    apply via d t ht ⟨w-1,by omega⟩
    rw [pos,← Int.natCast_mul]
    simp only [d,Odd.ray,if_true]
    omega
  refine ⟨⟨Odd.zero r,⟨0,by omega⟩,⟨x.toNat,by omega⟩⟩,fun f => ?_⟩
  change f (x.toNat : Int) = f x
  rw [Int.toNat_of_nonneg (by omega)]

def pulse (r T : Nat) (x : Int) : Bool := decide (x = -((T*r : Nat) : Int))

/-- A short ring identifies two positions distinguished by a single
launch. The two queries are chosen without knowing the ring contents
or its placement. Each run uses just one of them. -/
theorem pair (hw : 0 < w) (pos : 0 < n) (short : n < w + 2*(T*r)) :
    ∃ a b : Plan w r T,
      a.read ((scan r w).diary (a.start,pulse r T) T) = true ∧
      b.read ((scan r w).diary (b.start,pulse r T) T) = false ∧
      ∀ m (z : Fin n → Bool),
        a.read ((scan r w).ringDiary pos m (a.start,z) T) =
        b.read ((scan r w).ringDiary pos m (b.start,z) T) := by
  let x := -((T*r : Nat) : Int)
  obtain ⟨a,ha⟩ := locate (T := T) (r := r) hw x (by omega) (by omega)
  obtain ⟨b,hb⟩ := locate (T := T) (r := r) hw (x+n) (by omega) (by omega)
  have diff : x+n ≠ x := by omega
  refine ⟨a,b,?_,?_,?_⟩
  · rw [ha]
    exact decide_eq_true rfl
  · rw [hb]
    exact decide_eq_false diff
  · intro m z
    rw [unroll,unroll,ha,hb]
    have wrap_eq : wrap pos (x+n+m) = wrap pos (x+m) := by
      rw [show x+n+m = x+m+n by omega]
      apply Fin.ext
      simp [wrap, Int.add_emod]
    unfold liftRing
    rw [wrap_eq]

end Probe

/-- The worst-case size reverts to the full launch cone when the ring
must work for every choice of the controller's initial state. -/
theorem blind (hw : 0 < w) : Blind w r T n ↔ w + 2*(T*r) ≤ n := by
  constructor
  · intro covers
    obtain ⟨pos,m,z,h⟩ := covers _ _ _ (Probe.inverse r w) (Probe.pulse r T)
    apply Nat.le_of_not_gt
    intro short
    obtain ⟨a,b,ha,hb,same⟩ := Probe.pair hw pos short
    have e := same m z
    rw [← h,← h,ha,hb] at e
    contradiction
  · intro room A Q p _ f
    have pos : 0 < n := by omega
    let z : Fin n → A := copy (T*r) f
    refine ⟨pos,T*r,z,fun q => ?_⟩
    rw [unroll]
    have match0 : Midpoint.Same w (T*r) f (liftRing pos (T*r) z) := by
      intro x lo hi
      exact (matching _ _ _ x lo (by omega)).symm
    funext t
    have h := Midpoint.forward (p := p) T (q,f) (q,liftRing pos (T*r) z)
      0 rfl match0 t.val (by omega)
    rw [Nat.zero_add] at h
    exact Prod.ext h.1 (Midpoint.observe h.2)

/-! ## A fair private coin and two equally likely worlds

One experiment specifies the line, protocol, two initial controller states
and decision rule. The ring chooses its placement and cells without seeing
the coin. A true verdict means line. The score counts correct verdicts
among the four equiprobable pairs of world and coin.
-/

namespace Game

abbrev Record (A Q : Type) (w T : Nat) := Fin (T+1) → Q × (Fin w → A)

structure Test (w r T : Nat) where
  A : Type
  Q : Type
  p : Protocol A Q r w
  inv : LocalInverse p r
  f : Int → A
  seed : Bool → Q
  guess : Bool → Record A Q w T → Bool

def Test.line (e : Test w r T) (b : Bool) :=
  e.guess b (e.p.diary (e.seed b,e.f) T)

def Test.ring (e : Test w r T) (pos : 0 < n) (m : Nat) (z : Fin n → e.A) (b : Bool) :=
  e.guess b (e.p.ringDiary pos m (e.seed b,z) T)

def points (line ring : Bool → Bool) : Nat :=
  (line false).toNat + (line true).toNat + (!ring false).toNat + (!ring true).toNat

def Test.score (e : Test w r T) (pos : 0 < n) (m : Nat) (z : Fin n → e.A) : Nat :=
  points e.line (e.ring pos m z)

/-- The experiment guarantees at least the given score against every fixed ring. -/
def Achievable (w r T n k : Nat) : Prop :=
  ∃ e : Test w r T, ∀ (pos : 0 < n) (m : Nat) (z : Fin n → e.A), k ≤ e.score pos m z

private theorem same (u : Bool → Bool) : points u u = 2 := by
  unfold points
  cases u true <;> cases u false <;> rfl

private theorem one_match (u v : Bool → Bool) (h : u false = v false) :
    points u v ≤ 3 := by
  unfold points
  rw [h]
  cases v false <;> cases u true <;> cases v true <;> decide

/-- Achieve exactly three correct verdicts with the same two probes
for every launch on a ring of this size. -/
theorem three_of_four (hw : 0 < w) (pos : 0 < n) (short : n < w + 2*(T*r)) :
    ∃ e : Test w r T, ∀ m z, e.score pos m z = 3 := by
  obtain ⟨a,b,ha,hb,hr⟩ := Probe.pair hw pos short
  let e : Test w r T := {
    A := Bool
    Q := Probe.Tape r
    p := Probe.scan r w
    inv := Probe.inverse r w
    f := Probe.pulse r T
    seed := fun c => if c then b.start else a.start
    guess := fun c h => if c then !b.read h else a.read h }
  refine ⟨e,fun m z => ?_⟩
  simp only [Test.score,points,Test.line,Test.ring,e,Bool.false_eq_true,
    if_false,if_true,ha,hb,hr]
  cases b.read ((Probe.scan r w).ringDiary pos m (b.start,z) T) <;> rfl

theorem advantage (hw : 0 < w) (pos : 0 < n) :
    Achievable w r T n 3 ↔ n < w + 2*(T*r) := by
  constructor
  · rintro ⟨e,good⟩
    apply Nat.lt_of_not_ge
    intro room
    obtain ⟨_,m,z,h⟩ := (blind hw).mpr room _ _ _ e.inv e.f
    have eq : e.line = e.ring pos m z := by
      funext b
      unfold Test.line Test.ring
      rw [h]
    have impossible := good pos m z
    rw [Test.score,← eq,same] at impossible
    omega
  · intro short
    obtain ⟨e,score⟩ := three_of_four hw pos short
    exact ⟨e,fun _ m z => Nat.le_of_eq (score m z).symm⟩

/-- At or above the midpoint bound, a ring chosen for just the first outcome
of the coin forces one wrong verdict. Below it one fixed run rules out
every possible ring and no coin is needed. -/
theorem perfect (hw : 0 < w) :
    Achievable w r T n 4 ↔ n < w + 2*(((T+1)/2)*r) := by
  constructor
  · rintro ⟨e,good⟩
    apply Nat.lt_of_not_ge
    intro room
    obtain ⟨pos,m,z,h⟩ := (reversible hw).mpr room _ _ _ e.inv (e.seed false) e.f
    have eq : e.line false = e.ring pos m z false := by
      unfold Test.line Test.ring
      rw [h]
    have bad := Nat.le_trans (good pos m z) (one_match _ _ eq)
    omega
  · intro short
    classical
    let k := (T-1)/2
    let p := Odd.experiment r w k
    let f := Odd.launch r k
    let e : Test w r T := {
      A := Odd.Cell r
      Q := Nat
      p := p
      inv := Odd.inverse r w k
      f := f
      seed := fun _ => 0
      guess := fun _ h => decide (h = p.diary (0,f) T) }
    refine ⟨e,fun pos m z => ?_⟩
    have miss : p.ringDiary pos m (0,z) T ≠ p.diary (0,f) T := by
      intro h
      exact Nat.not_le_of_gt short (Odd.lower hw r T pos m 0 z h.symm)
    simp [Test.score,points,Test.line,Test.ring,e,miss]

private theorem Achievable.weaken {k j : Nat} (h : Achievable w r T n k) (le : j ≤ k) :
    Achievable w r T n j := by
  obtain ⟨e,good⟩ := h
  exact ⟨e,fun pos m z => Nat.le_trans le (good pos m z)⟩

/-- Best guaranteed number of correct verdicts out of four equally likely
cases. The experimenter knows the candidate size n and picks the line. -/
def value (w r T n : Nat) : Nat :=
  if n < w + 2*(((T+1)/2)*r) then 4 else
  if n < w + 2*(T*r) then 3 else 2

theorem optimal (hw : 0 < w) (pos : 0 < n) (k : Nat) :
    Achievable w r T n k ↔ k ≤ value w r T n := by
  constructor
  · intro h
    unfold value
    split
    · obtain ⟨e,good⟩ := h
      let z : Fin n → e.A := fun _ => e.f 0
      apply Nat.le_trans (good pos 0 z)
      have cap (a b : Bool → Bool) : points a b ≤ 4 := by
        unfold points
        cases a false <;> cases a true <;> cases b false <;> cases b true <;> decide
      exact cap _ _
    · next big =>
      split
      · apply Nat.le_of_not_gt; intro too_many
        exact big ((perfect hw).mp (h.weaken (by omega)))
      · next full =>
        apply Nat.le_of_not_gt; intro too_many
        exact full ((advantage hw pos).mp (h.weaken (by omega)))
  · intro floor
    apply Achievable.weaken _ floor
    unfold value
    split
    · next small => exact (perfect hw).mpr small
    · split
      · next small => exact (advantage hw pos).mpr small
      · let e : Test w r T := {
          A := Bool
          Q := Probe.Tape r
          p := Probe.scan r w
          inv := Probe.inverse r w
          f := Probe.pulse r T
          seed := fun _ => (Odd.zero r,none)
          guess := fun _ _ => true }
        exact ⟨e,fun _ _ _ => Nat.le_refl _⟩

/-- One observed site, two steps. A three-site ring is large enough for
any fixed run, yet one private coin gives a sharp success rate of 3/4. -/
theorem three_sites :
    CoversBothWays 1 1 2 3 ∧ Achievable 1 1 2 3 3 ∧ ¬Achievable 1 1 2 3 4 := by
  rw [reversible (by decide),advantage (by decide) (by decide),perfect (by decide)]
  decide

end Game
end Distinctions.Observer.RallyTwin
