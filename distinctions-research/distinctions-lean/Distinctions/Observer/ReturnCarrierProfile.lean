module

public import Distinctions.Observer.ReturnCarrierContinuation
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A positive six-interval realization

Measure strengths in units of the incident bound g. A unit of time
is π/(2g). In the spatial implementation a co-moving separation fixes
the overlap fraction f for the duration of the encounter.
-/

noncomputable section
namespace Distinctions.Observer.ReturnCarrier
open Complex Real

structure Interval where
  duration : ℝ
  ab : ℝ
  bc : ℝ
  ac : ℝ

def Interval.allowed (s : Interval) : Prop :=
  0 ≤ s.duration ∧ 0 ≤ s.ab ∧ 0 ≤ s.bc ∧ 0 ≤ s.ac ∧
    s.ab + s.ac ≤ 1 ∧ s.ab + s.bc ≤ 1 ∧ s.bc + s.ac ≤ 1

def Interval.action (s : Interval) : ℝ := s.duration * (s.ab + s.bc + s.ac) * π / 2

def Interval.gate (s : Interval) : Gate :=
  pulse (angles (s.duration*s.ab*π/2) (s.duration*s.bc*π/2) (s.duration*s.ac*π/2)) 1

def profile (f : ℝ) : List Interval :=
  [⟨1-f,1,0,0⟩, ⟨f,1/2,1/2,0⟩, ⟨1-f,0,1,0⟩,
   ⟨8*(1-f)/3,1/2,1/8,1/2⟩, ⟨13*f/6,5/13,5/13,8/13⟩, ⟨f,1,0,0⟩]

theorem admissible {f : ℝ} (left : 0 ≤ f) (right : f ≤ 1) :
    ∀ s ∈ profile f, s.allowed := by
  simp [profile, Interval.allowed]
  norm_num
  all_goals repeat' first | constructor | linarith

theorem action (f : ℝ) : ((profile f).map Interval.action).sum = 5 * π / 2 := by
  simp [profile, Interval.action]
  ring

theorem elapsed (f : ℝ) : ((profile f).map Interval.duration).sum = 14/3 - f/2 := by
  simp [profile]
  ring

/-- Starting at signed position −1/2, every interval is within four length units. -/
theorem reach {f : ℝ} (left : 1/3 ≤ f) (right : f ≤ 2/3)
    (p r : List Interval) (cut : profile f = p ++ r) :
    -4 ≤ -(1/2) + (p.map Interval.duration).sum ∧
    -(1/2) + (p.map Interval.duration).sum ≤ 4 := by
  have pos := admissible (f := f) (by linarith) (by linarith)
  rw [cut] at pos
  have nonneg (l : List Interval) (sub : ∀ s ∈ l, s ∈ p ++ r) :
      0 ≤ (l.map Interval.duration).sum := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hy
    exact (pos s (sub s hs)).1
  have endAt := elapsed f
  rw [cut, List.map_append, List.sum_append] at endAt
  have before := nonneg p (fun s hs => List.mem_append_left r hs)
  have after := nonneg r (fun s hs => List.mem_append_right p hs)
  constructor <;> linarith

theorem scale {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (H : R) (t : ℝ) :
    pulse ((t : ℂ) • H) 1 = pulse H t := by
  unfold pulse
  congr 1
  push_cast
  module

theorem gateA (t : ℝ) : Interval.gate ⟨t,1,0,0⟩ = pulse A (t*π/2) := by
  rw [← scale]
  unfold Interval.gate angles
  congr 1
  push_cast
  module

theorem gateB (t : ℝ) : Interval.gate ⟨t,0,1,0⟩ = pulse B (t*π/2) := by
  rw [← scale]
  unfold Interval.gate angles
  congr 1
  push_cast
  module

theorem gateAB (t : ℝ) : Interval.gate ⟨t,1/2,1/2,0⟩ = pulse (A+B) (t*π/4) := by
  rw [← scale]
  unfold Interval.gate angles
  congr 1
  push_cast
  module

theorem gateSoloFix (t : ℝ) : Interval.gate ⟨8*t/3,1/2,1/8,1/2⟩ = soloFix (t*π/2) := by
  unfold Interval.gate soloFix
  congr 2 <;> ring

theorem gateJointFix (t : ℝ) : Interval.gate ⟨13*t/6,5/13,5/13,8/13⟩ = jointFix (t*π/4) := by
  unfold Interval.gate jointFix
  congr 2 <;> ring

/-- Both directions of a traversal use exactly the same six local interactions. -/
theorem two_ways (f : ℝ) :
    (((profile f).reverse.map Interval.gate).prod = (-I) • A) ∧
    (((profile f).map Interval.gate).prod = (-I) • A) := by
  let a := (1-f)*π/2
  let x := f*π/4
  have h : a + 2*x = π/2 := by unfold a x; ring
  have e : f*π/2 = 2*x := by unfold x; ring
  have forward := complete a x h
  have backward := complete_reverse a x h
  simp only [finish, interrupted, mul_assoc] at forward
  simp only [mul_assoc] at backward
  simp only [profile, List.reverse_cons, List.reverse_nil, List.append_nil, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    gateA, gateB, gateAB, gateSoloFix, gateJointFix, e]
  exact ⟨forward, backward⟩

end Distinctions.Observer.ReturnCarrier
