module

public import Traffic

@[expose] public section

/-!
# Sustainable output after changes in stock

A signed detector can count release, replacement, or another paired
operation. Add a gradient of stored material to its score. If stocks
return, the total does not change. At a nonreturning endpoint the net
change must be included. This can improve the traffic bound considerably
when each output needs several transitions.

The theorems concern finite windows with supplied gross traffic and
stock accounting. A long sequence of windows may use different tables.
No drive protocol, steady law, or energetic conversion is assumed.
-/
namespace Traffic
open Seed
namespace Table
variable {α V : Type} (M : Table α)

theorem combine_credit (xs : List α) (d g : α → Int) (k : Int) :
    M.signed xs (fun x => k*d x + g x) = k*M.signed xs d + M.signed xs g := by
  unfold signed
  simp only [Int.mul_add,Int.mul_left_comm _ k,sum_add,sum_mul]

/-- At least R units of net output in a window with traffic load ≤ A. -/
theorem required_cost {xs : List α} {q : Int} {r : α → Int}
    (h : M.Exact xs q r) (d : α → Int) {R A : Int}
    (relevant : 0 ≤ R) (earned : R ≤ M.signed xs d) (cap : M.load xs d ≤ A) :
    sq (q * R) ≤ A * M.cost xs r := by
  have p := Int.le_of_lt h.1
  apply Int.le_trans (Int.mul_self_le_mul_self (Int.mul_nonneg p relevant)
    (Int.mul_le_mul_of_nonneg_left earned p))
  exact Int.le_trans (M.signed_limit h d)
    (Int.mul_le_mul_of_nonneg_right cap (M.cost_nonneg _ _))

/-- Uniform positive output per period with bounded traffic per
period forces asymmetry cost at least linear in the number of periods.
Both hypotheses can be window averages. -/
theorem operating_rate {xs : List α} {q n rate cap : Int} {r : α → Int}
    (h : M.Exact xs q r) (d : α → Int) (periods : 0 < n) (positive : 0 ≤ rate)
    (work : n*rate ≤ M.signed xs d) (limited : M.load xs d ≤ n*cap) :
    n * sq (q*rate) ≤ cap * M.cost xs r := by
  have z := M.required_cost h d (Int.mul_nonneg (Int.le_of_lt periods) positive) work limited
  rw [Int.mul_left_comm q,product_sq,sq,Int.mul_assoc,Int.mul_assoc n cap] at z
  exact Int.le_of_mul_le_mul_left z periods

/-- A finite initial stock may subsidize a finite run. A stock change
of at least -draw limits the subsidy, including in nonstationary runs. -/
theorem finite_stock {xs : List α} {q k due draw : Int} {r : α → Int}
    (h : M.Exact xs q r) (d stock : α → Int) (units : 0 ≤ k)
    (demand : due ≤ M.signed xs d) (drawdown : -draw ≤ M.signed xs stock)
    (shortfall : 0 ≤ k * due - draw) :
    sq (q*(k*due-draw)) ≤ M.load xs (fun x => k*d x + stock x) * M.cost xs r := by
  apply M.required_cost h _ shortfall _ (Int.le_refl _)
  rw [M.combine_credit]
  have j := Int.mul_le_mul_of_nonneg_left demand units
  omega

variable (N : Table (Edge V))

/-- Vanishing net change in every vertex stock, expressed by testing
against arbitrary integer potentials. Reversing an edge negates its gain. -/
def Closed (xs : List (Edge V)) :=
  ∀ f : V → Int, N.signed xs (grad f) = 0

def adjusted (d : Edge V → Int) (k : Int) (f : V → Int) (e : Edge V) :=
  k*d e + grad f e

theorem cycle_bound {xs : List (Edge V)} {q : Int} {r : Edge V → Int}
    (h : N.Exact xs q r) (returns : N.Closed xs) (d : Edge V → Int)
    (k : Int) (f : V → Int) :
    sq (q * (k*N.signed xs d)) ≤ N.load xs (adjusted d k f) * N.cost xs r := by
  have b := N.signed_limit h (adjusted d k f)
  unfold adjusted at *
  rwa [N.combine_credit,returns f,Int.add_zero] at b

theorem gradient_stalls {xs : List (Edge V)} (returns : N.Closed xs)
    (d : Edge V → Int) (f : V → Int)
    (localRule : ∀ x ∈ xs, d x = grad f x) : N.signed xs d = 0 := by
  rw [← returns f]
  unfold signed S
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [localRule x hx]

/-- If an adjustment saturates the cost bound, no other potential can
give a smaller load at the same scale when the cost is positive. -/
theorem optimal_adjustment {xs : List (Edge V)} {q : Int} {r : Edge V → Int}
    (h : N.Exact xs q r) (returns : N.Closed xs) (d : Edge V → Int)
    (k : Int) (f : V → Int) (positive : 0 < N.cost xs r)
    (sharp : sq (q * (k*N.signed xs d)) = N.load xs (adjusted d k f) * N.cost xs r)
    (g : V → Int) :
    N.load xs (adjusted d k f) ≤ N.load xs (adjusted d k g) := by
  have b := N.cycle_bound h returns d k g
  rw [sharp,Int.mul_comm _ (N.cost xs r),Int.mul_comm _ (N.cost xs r)] at b
  exact Int.le_of_mul_le_mul_left b positive

end Table

/-! ## A closed three-stage machine

In one window each stage is traversed three times forward and once
backward. The first stage earns one credit in its forward direction.
The detector alone sees cost at least one. Distributing three credits
around the cycle by a potential raises the lower bound to three, which
is exactly the total cost. -/
namespace Cycle
open Table

abbrev E := Edge Nat
def steps : List E := [⟨0,1,0⟩,⟨1,2,1⟩,⟨2,0,2⟩]
def machine : Table E := ⟨fun _ => 3,fun _ => 1⟩
def output (e : E) : Int := if e.label = 0 then 1 else 0
def stages (v : Nat) : Int := if v = 0 then 2 else if v = 1 then 0 else 1

theorem machine_exact : machine.Exact steps 2 (fun _ => 1) := by
  refine ⟨by decide,?_⟩
  intro _ _
  change (4 : Int) * 1 = 2 * 2
  decide

theorem closed_machine : machine.Closed steps := by
  intro f
  change 2*(f 1-f 0) + (2*(f 2-f 1) + (2*(f 0-f 2) + 0)) = 0
  omega

theorem strict_gain :
    machine.signed steps output = 2 ∧ machine.load steps output = 4 ∧
    machine.load steps (adjusted output 3 stages) = 12 ∧
    machine.cost steps (fun _ => 1) = 12 ∧
    sq (2*machine.signed steps output) <
      machine.load steps output * machine.cost steps (fun _ => 1) ∧
    sq (2*(3*machine.signed steps output)) =
      machine.load steps (adjusted output 3 stages) * machine.cost steps (fun _ => 1) := by
  decide

theorem best_load (g : Nat → Int) :
    12 ≤ machine.load steps (adjusted output 3 g) := by
  rw [← strict_gain.2.2.1]
  exact machine.optimal_adjustment machine_exact closed_machine output 3 stages
    (by decide) strict_gain.2.2.2.2.2 g

end Cycle
end Traffic
