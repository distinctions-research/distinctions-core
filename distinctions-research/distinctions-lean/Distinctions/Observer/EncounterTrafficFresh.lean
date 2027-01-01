module

public import Distinctions.Observer.EncounterTrafficHistory

@[expose] public section

/-!
# First encounters in both traffic rules

Freshness is evaluated on incoming slots. A compulsory turn acts
on the two jobs at that date. The two rules give identical counts
over nine contacts. Only the sum rule ever requires a turn on a
first meeting of jobs.
-/

namespace Distinctions.Observer.EncounterTraffic

theorem fresh_map {X Y : Type} (g : X → Y) (hg : Function.Injective g)
    (A : ℤ → Phase → X) (B : ℤ → Phase → Y)
    (e : ∀ m u, g (A m u) = B m u) (n : ℤ) (t : Phase) :
    Fresh A n t ↔ Fresh B n t := by
  simp only [Fresh, ← e, ne_eq, hg.eq_iff]

def readBody (f : Bool) (a b z : ℤ) : Bool × ℤ :=
  (false, if f then z - 3*a + 3*b else -(z - 3*a + 3*b))

def readRival (f : Bool) (a b : ℤ) (z : Bool × ℤ) : Bool × ℤ :=
  orient f (z.1, z.2 - label z.1 a b)

theorem faithful (f : Bool) (a b : ℤ) : Function.Injective (readRival f a b) := by
  rintro ⟨g,i⟩ ⟨h,j⟩ e
  cases f <;> cases g <;> cases h <;> simp [readRival, orient] at e ⊢ <;> omega

theorem shifted (f : Bool) (a b n : ℤ) (z : Bool × ℤ) :
    readRival f a b (z.1, z.2 + label z.1 (a + east f n) (b + north f n)) =
      ((orient f z).1, (orient f z).2 + if (orient f z).1 then 0 else 3*n) := by
  rcases z with ⟨g,i⟩
  cases f <;> cases g <;> simp [readRival, orient, label, east, north] <;> omega

variable (r f : Bool) (a b n : ℤ) (t : Phase)

def bodyAt : ℤ := core (path r f a b n t)

def rivalAt : Bool × ℤ := job r (opposite (path r f a b n t))

theorem read_body : readBody f a b (bodyAt r f a b n t) = visit (bodies r f) n t := by
  cases f <;> simp [bodyAt, readBody, bodies, visit, core, path, move, east, north] <;> omega

theorem read_rival : readRival f a b (rivalAt r f a b n t) = visit (rivals r) n t := by
  unfold rivalAt path
  change readRival f a b (job r (move _ _ (opposite (rep r f t)))) = _
  rw [job_move, shifted, rival_table]
  rfl

theorem first_body : Fresh (bodyAt r f a b) n t ↔ bodyDates r t := by
  have inj : Function.Injective (readBody f a b) := by
    intro x y e
    cases f <;> simp [readBody] at e <;> omega
  rw [fresh_map _ inj _ _ (read_body r f a b), fresh_iff _ (body_table r f).1]
  exact (body_table r f).2 t

theorem first_rival : Fresh (rivalAt r f a b) n t ↔ rivalDates r t := by
  rw [fresh_map _ (faithful f a b) _ _ (read_rival r f a b), fresh_iff _ (partner_table r).1]
  exact (partner_table r).2 t

theorem compulsory_table : ∀ r f t,
    (rivalDates r t ∧ turn r (rep r f t)) ↔ (r = true ∧ t = 5) := by decide

theorem first_compulsory :
    (Fresh (rivalAt r f a b) n t ∧ turn r (path r f a b n t)) ↔ (r = true ∧ t = 5) := by
  rw [first_rival, path, turn_move, compulsory_table]

end Distinctions.Observer.EncounterTraffic
