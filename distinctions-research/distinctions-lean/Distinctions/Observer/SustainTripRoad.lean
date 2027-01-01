module

public import Distinctions.Observer.SustainTripReturn

@[expose] public section

/-!
# Follow one job through all 4d flights

A flight to the left decreases both the column and the delay. A flight
to the right preserves the delay. Waiting takes two steps of physical
time and decreases the delay by one. Each rule names the departure
and arrival ports explicitly. An invalid boundary crossing has no rule.
-/

namespace Distinctions.Observer.WitnessTurn.Route.Trip.Road

inductive Port
  | right
  | left
  | relay

open Port

def cycle : Port → Port
  | right => left
  | left => relay
  | relay => right

variable {V : Type} [InvolutiveNeg V]

structure Job (V : Type) where
  column : ℕ
  delay : ℕ
  depth : ℕ
  port : Port
  state : V × V

def visit (p : Patch) (x : Job V) : Job V :=
  let c := (p x.column x.delay).1
  { x with port := if turns c then cycle x.port else x.port,
           state := Echo.imprint c x.state }

/-- Only flights inside the patch coordinate system are needed. -/
inductive Flight : Job V → Job V → Prop
  | west (j t n : ℕ) (v : V × V) :
    Flight ⟨j+1,t+1,n,left,v⟩ ⟨j,t,n+1,left,v⟩
  | stay (j t n : ℕ) (v : V × V) :
    Flight ⟨j,t+1,n,relay,v⟩ ⟨j,t,n+2,relay,v⟩
  | east (j t n : ℕ) (v : V × V) :
    Flight ⟨j,t,n,right,v⟩ ⟨j+1,t,n+1,right,v⟩

inductive Path (p : Patch) : Job V → ℕ → Job V → Prop
  | start (x) : Path p x 0 x
  | extend {x n y z} : Path p x n y → Flight (visit p y) z → Path p x (n+1) z

omit [InvolutiveNeg V] in
theorem Flight.destination {x y z : Job V} (a : Flight x y) (b : Flight x z) : y = z := by
  cases a <;> cases b <;> rfl

theorem Path.unique {p : Patch} {x y z : Job V} {n : ℕ}
    (a : Path p x n y) (b : Path p x n z) : y = z := by
  induction a generalizing z with
  | start => cases b; rfl
  | extend _ h ih =>
    cases b with
    | extend k l =>
      cases ih k
      exact h.destination l

theorem Path.join {p : Patch} {x y z : Job V} {m n : ℕ}
    (a : Path p x m y) (b : Path p y n z) : Path p x (m+n) z := by
  induction b with
  | start => exact a
  | extend _ h ih => exact ih.extend h

variable {p : Patch} {d : ℕ}

theorem straight {j t : ℕ} (h : flags p j t = false)
    (n : ℕ) (s : Port) (v : V × V) :
    visit p ⟨j,t,n,s,v⟩ = ⟨j,t,n,s,v⟩ := by
  have c : (p j t).1 ≠ 1 ∧ (p j t).1 ≠ 2 := by
    have f : ∀ z, turns z = false → z ≠ 1 ∧ z ≠ 2 := by decide
    exact f _ h
  unfold flags at h
  simp [visit,h,Echo.imprint,c.1,c.2]

theorem bend {j t : ℕ} (h : flags p j t = true)
    (n : ℕ) (s : Port) (v : V × V) :
    visit p ⟨j,t,n,s,v⟩ = ⟨j,t,n,cycle s,Echo.imprint (p j t).1 v⟩ := by
  unfold flags at h
  simp [visit,h]

theorem outbound (q : Qualifies (flags p) d) (v : V × V) :
    Path p ⟨d,2*d+d,0,right,v⟩ d ⟨0,2*d,d,left,Echo.imprint (p d (2*d+d)).1 v⟩ := by
  let w := Echo.imprint (p d (2*d+d)).1 v
  have travel (m : ℕ) (hm : 0 < m) (le : m ≤ d) :
      Path p ⟨d,2*d+d,0,right,v⟩ m ⟨d-m,2*d+(d-m),m,left,w⟩ := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases z : m = 0
      · subst m
        apply (Path.start _).extend
        rw [bend q.launch]
        exact (show Flight (⟨d,2*d+d,0,left,w⟩ : Job V)
          ⟨d-1,2*d+(d-1),1,left,w⟩ by
            convert Flight.west (d-1) (2*d+(d-1)) 0 w using 2 <;> omega)
      apply (ih (by omega) (by omega)).extend
      rw [straight (q.out _ (by omega) (by omega))]
      convert Flight.west (d-(m+1)) (2*d+(d-(m+1))) m w using 2 <;> omega
  simpa only [Nat.sub_self,Nat.add_zero] using travel d q.pos le_rfl

theorem waiting (q : Qualifies (flags p) d) (v : V × V) :
    Path p ⟨0,2*d,d,left,v⟩ (2*d) ⟨0,0,5*d,relay,Echo.imprint (p 0 (2*d)).1 v⟩ := by
  let w := Echo.imprint (p 0 (2*d)).1 v
  have pos := q.pos
  have stays (m : ℕ) (hm : 0 < m) (le : m ≤ 2*d) :
      Path p ⟨0,2*d,d,left,v⟩ m ⟨0,2*d-m,d+2*m,relay,w⟩ := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases z : m = 0
      · subst m
        apply (Path.start _).extend
        rw [bend q.left]
        change Flight (⟨0,2*d,d,relay,w⟩ : Job V) ⟨0,2*d-1,d+2*1,relay,w⟩
        convert Flight.stay 0 (2*d-1) d w using 2
        omega
      apply (ih (by omega) (by omega)).extend
      rw [straight (q.wait _ (by omega) (by omega))]
      convert Flight.stay 0 (2*d-(m+1)) (d+2*m) w using 2
      omega
  simpa only [Nat.sub_self,show d+2*(2*d) = 5*d by omega] using stays (2*d) (by omega) le_rfl

theorem inbound (q : Qualifies (flags p) d) (v : V × V) :
    Path p ⟨0,0,5*d,relay,v⟩ d ⟨d,0,6*d,right,Echo.imprint (p 0 0).1 v⟩ := by
  let w := Echo.imprint (p 0 0).1 v
  have travel (m : ℕ) (hm : 0 < m) (le : m ≤ d) :
      Path p ⟨0,0,5*d,relay,v⟩ m ⟨m,0,5*d+m,right,w⟩ := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases z : m = 0
      · subst m
        apply (Path.start _).extend
        rw [bend q.depart]
        exact Flight.east 0 0 (5*d) w
      apply (ih (by omega) (by omega)).extend
      rw [straight (q.back _ (by omega) le)]
      exact Flight.east m 0 (5*d+m) w
  simpa only [show 5*d+d = 6*d by omega] using travel d q.pos le_rfl

/-- From the initial right port the unique 4d-flight path arrives at
depth 6d. The final visit changes it to the left port and acts by the
four imprints used in the reference test. -/
theorem return_path (q : Cut.Trips d) (v : V × V) :
    ∃! y, Path (Cut.run q.val) ⟨d,2*d+d,0,right,v⟩ (4*d) y ∧
        visit (Cut.run q.val) y = ⟨d,0,6*d,left,Cut.output q v⟩ := by
  have h := ((outbound q.property v).join (waiting q.property _)).join (inbound q.property _)
  rw [show d+2*d+d = 4*d by omega] at h
  refine ⟨_,⟨h,?_⟩,fun _ k => k.1.unique h⟩
  exact bend (p := Cut.run q.val) (j := d) (t := 0) (Cut.final_turn q) _ _ _


/-- Three actual turns always give a vector orthogonal to the initial
Bell vector. This calculation allows repeated colors. -/
theorem three {a b c : Color} (ha : turns a) (hb : turns b) (hc : turns c) :
    Cut.overlap (Echo.imprint c (Echo.imprint b (Echo.imprint a Cut.bell))) = 0 := by
  have one : ∀ t, turns t → t = 1 ∨ t = 2 := by decide
  rcases one a ha with rfl|rfl <;> rcases one b hb with rfl|rfl <;>
    rcases one c hc with rfl|rfl <;> rfl

inductive Corner
  | launch
  | arrive
  | depart
  | finish

/-- Skip the indicated imprint while keeping the same controls and flights. -/
noncomputable def missing (q : Cut.Trips d) (which : Corner) : Cut.Vector :=
  let a := Echo.imprint (Cut.run q.val d (2*d+d)).1 (V := ℤ × ℤ)
  let b := Echo.imprint (Cut.run q.val 0 (2*d)).1 (V := ℤ × ℤ)
  let c := Echo.imprint (Cut.run q.val 0 0).1 (V := ℤ × ℤ)
  let z := Echo.imprint (Cut.run q.val d 0).1 (V := ℤ × ℤ)
  match which with
  | .launch => z (c (b Cut.bell))
  | .arrive => z (c (a Cut.bell))
  | .depart => z (b (a Cut.bell))
  | .finish => c (b (a Cut.bell))

theorem omission (q : Cut.Trips d) (which : Corner) :
    Cut.overlap (missing q which) = 0 := by
  cases which with
  | launch => exact three q.property.left q.property.depart (Cut.final_turn q)
  | arrive => exact three q.property.launch q.property.depart (Cut.final_turn q)
  | depart => exact three q.property.launch q.property.left (Cut.final_turn q)
  | finish => exact three q.property.launch q.property.left q.property.depart

end Distinctions.Observer.WitnessTurn.Route.Trip.Road
