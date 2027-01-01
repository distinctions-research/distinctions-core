module

public import Collision
public import Lifetime

@[expose] public section

/-!
# Transition counts and work in the reversible contact

There are x positive and y negative reports. Draw three distinct
members uniformly in order. The cell weights are a fresh and b spent.
All counts are numerators with denominator (a+b)(x+y)(x+y-1)(x+y-2).
Only nonnegative populations and weights have a counting interpretation.
-/
namespace Collision
open Seed

macro "renewal_poly" : tactic => `(tactic| (
  simp only [Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_neg,
    Int.neg_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,
    Int.one_mul,Int.zero_mul,Int.mul_zero] <;>
  (try simp only [← Int.mul_assoc]) <;> omega))

abbrev Meter := Bool → Bool → Bool → Bool → Int

def posStep (l r t u : Bool) : Int :=
  if t then 0 else ((contact l r ⟨t,false⟩ u).1.report.toNat : Int)

def negStep (l r t u : Bool) : Int :=
  if t then ((! (contact l r ⟨t,false⟩ u).1.report).toNat : Int) else 0

def work (l r t u : Bool) := flow l r ⟨t,false⟩ u
def directed (l r t u : Bool) := signed l r ⟨t,false⟩ u

theorem independent_of_mask (l r t u m : Bool) :
    (contact l r ⟨t,m⟩ u).1.report = (contact l r ⟨t,false⟩ u).1.report ∧
    flow l r ⟨t,m⟩ u = work l r t u ∧ signed l r ⟨t,m⟩ u = directed l r t u := by
  decide +revert

def atCell (x y : Int) (f : Meter) (u : Bool) :=
  x*(x-1)*(x-2)*f true true true u +
  y*(y-1)*(y-2)*f false false false u +
  x*(x-1)*y*(f true true false u + f true false true u + f false true true u) +
  y*(y-1)*x*(f false false true u + f false true false u + f true false false u)

def count (a b x y : Int) (f : Meter) :=
  a * atCell x y f false + b * atCell x y f true

def pairs (n : Int) := (n-1)*(n-2)
def trials (a b n : Int) := (a+b)*n*pairs n
def rise (a b x y : Int) := y*(b*pairs (x+y)+(a-b)*x*(x-1))
def drift (a b x y : Int) := rise a b x y - rise a b y x
def flips (a b x y : Int) := rise a b x y + rise a b y x

theorem normalize (a b x y : Int) :
    count a b x y (fun _ _ _ _ => 1) = trials a b (x+y) := by
  unfold count atCell trials pairs; renewal_poly

theorem up (a b x y : Int) : count a b x y posStep = rise a b x y := by
  unfold count atCell rise pairs
  simp [posStep,contact,write]
  renewal_poly

theorem down (a b x y : Int) : count a b x y negStep = rise a b y x := by
  unfold count atCell rise pairs
  simp [negStep,contact,write]
  renewal_poly

theorem dissipation (a b x y : Int) : count a b x y work =
    (x+y-2)*((a+3*b)*x*y-b*(x+y)*(x+y-1)) := by
  unfold count atCell
  simp [work,flow,contact,burn]
  renewal_poly

theorem alignment (a b x y : Int) : count a b x y directed =
    (x-y)*((a+b)*x*y-b*pairs (x+y)) := by
  unfold count atCell pairs
  simp [directed,signed,heading,flow,contact,burn]
  renewal_poly

theorem feedback (a b x y : Int) :
    drift a b x y = (x-y)*((a-b)*x*y-b*pairs (x+y)) := by
  unfold drift rise pairs; renewal_poly

theorem renewal_identity (a b x y : Int) :
    (a-b)*count a b x y directed - (a+b)*drift a b x y =
      2*b*b*(x-y)*pairs (x+y) := by
  rw [alignment,feedback]; renewal_poly

theorem neutral (b x y : Int) :
    rise b b x y = y*b*pairs (x+y) ∧ drift b b x y = -(x-y)*b*pairs (x+y) := by
  rw [feedback]; unfold rise
  constructor <;> renewal_poly

/-- Compare the upward rate with the reverse rate one level higher. -/
theorem adjacent_rates (a b x y : Int) :
    rise a b x y - rise a b (y-1) (x+1) =
      (x-y+1)*((a-b)*((x+1)*y-2)-b*pairs (x+y)) := by
  unfold rise pairs; renewal_poly

theorem symmetry_threshold (a b m : Int) :
    rise a b m m - rise a b (m-1) (m+1) =
      (m-1)*((a-5*b)*m + 2*a) := by
  rw [adjacent_rates]; unfold pairs; renewal_poly

end Collision
