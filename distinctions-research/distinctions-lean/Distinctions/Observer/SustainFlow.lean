module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit

/-! Sign counts k,l. Error e is the probability of a spent supply bit.
The four triple probabilities specify the entire joint kernel. -/

def total (N : ℝ) := N * (N-1) * (N-2)
def mixed (k l : ℝ) := k*(k-1)*l / total (k+l)
def same (k l : ℝ) := k*(k-1)*(k-2) / total (k+l)
def agree (k l : ℝ) := 1 - 2*k*l/((k+l)*(k+l-1))

structure Law where
  fu : ℝ
  fd : ℝ
  fs : ℝ
  bu : ℝ
  bd : ℝ
  bs : ℝ

namespace Law
variable (w : Law)
def up := w.fu + w.bu
def down := w.fd + w.bd
def sale := w.fu + w.fd + w.fs
def buy := w.bu + w.bd + w.bs
def idle := 1 - w.sale - w.buy
def net := w.sale - w.buy
def valid := 0 ≤ w.fu ∧ 0 ≤ w.fd ∧ 0 ≤ w.fs ∧ 0 ≤ w.bu ∧ 0 ≤ w.bd ∧ 0 ≤ w.bs ∧ 0 ≤ w.idle
end Law

def law (e k l : ℝ) : Law where
  fu := (1-e)/2 * mixed k l
  fd := (1-e)/2 * mixed l k
  fs := (1-e)/2 * (same k l + same l k)
  bu := e/2 * same l k
  bd := e/2 * same k l
  bs := e/2 * (same k l + same l k)

open Law
variable {k l : ℝ}

theorem triple_split (h : 2 < k+l) :
    mixed k l + mixed l k = (1 - agree k l)/2 ∧
    same k l + same l k = (3 * agree k l - 1)/2 := by
  have h₀ : 0 < k+l := by linarith
  have h₁ : 0 < k+l-1 := by linarith
  have h₂ : 0 < k+l-2 := by linarith
  unfold mixed same agree total
  rw [add_comm l k]
  constructor <;> field_simp <;> ring

theorem trade (e : ℝ) (h : 2 < k+l) :
    (law e k l).sale = (1-e)*agree k l/2 ∧
    (law e k l).buy = e*(3*agree k l-1)/2 := by
  obtain ⟨a,b⟩ := triple_split h
  simp only [sale,buy,law]
  rw [← mul_add, b]
  constructor
  · rw [a]
    ring
  · rw [← mul_add, add_comm (same l k), b]
    ring

theorem current (e : ℝ) (h : 2 < k+l) :
    (law e k l).net = ((1-4*e)*agree k l + e)/2 := by
  rw [net, (trade e h).1, (trade e h).2]
  ring

theorem drift (e : ℝ) (h : 2 < k+l) :
    2*((law e k l).up - (law e k l).down) =
    (k-l)/(k+l) * (k*l/((k+l-1)*(k+l-2)) - e) := by
  have h₀ : 0 < k+l := by linarith
  have h₁ : 0 < k+l-1 := by linarith
  have h₂ : 0 < k+l-2 := by linarith
  simp only [up,down,law,mixed,same,total,add_comm l k]
  field_simp
  ring


/-- At a noncentral drift zero, the exact finite-size correction is favorable. -/
theorem margin (e : ℝ) (h : 2 < k+l) (hz : k*l = e*(k+l-1)*(k+l-2)) :
    3*(law e k l).net - 1 =
      (1-15*e+24*e^2)/2 + 6*e*(1-4*e)/(k+l) := by
  rw [current e h, agree, mul_assoc 2 k l, hz]
  have h₀ : 0 < k+l := by linarith
  have h₁ : 0 < k+l-1 := by linarith
  field_simp
  ring

theorem blind_loss (f b : ℝ) (hf : f ≤ 1/4) (hb : 0 ≤ b) :
    3*(f-b)-1 ≤ -1/4 := by linarith

end Distinctions.Observer.Recruit
