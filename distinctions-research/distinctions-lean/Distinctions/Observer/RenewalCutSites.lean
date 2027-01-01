module

public import Distinctions.Observer.RenewalCutRate

@[expose] public section

/-!
# A density test on finite rings

Take X to be the legal configurations at a fixed weight and I the
sites. The sets of pending sites may overlap arbitrarily across
configurations. The independence assumption concerns the request
bits within one configuration. A site contributes once if its bit
is independently variable and still required at the cut.
-/

namespace Distinctions.Observer.RenewalCut

open Finset

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I]

def occurs (jobs : X → Finset I) (i : I) := univ.filter fun x => i ∈ jobs x

theorem incidences (jobs : X → Finset I) :
    ∑ i, (occurs jobs i).card = ∑ x, (jobs x).card := by
  have row (x : X) : ∑ i : I, (if i ∈ jobs x then 1 else 0 : ℕ) = (jobs x).card := by
    rw [← sum_filter]
    have eq : univ.filter (fun i => i ∈ jobs x) = jobs x := by ext; simp
    rw [eq,sum_const,smul_eq_mul,mul_one]
  have col (i : I) : ∑ x : X, (if i ∈ jobs x then 1 else 0 : ℕ) = (occurs jobs i).card := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]; rfl
  simp_rw [← col,← row]
  rw [sum_comm]

/-- If each site has a pending job in at least a fraction p/q of
states, the extra register must grow exponentially in the site count.
This uses counting measure on X, with no equilibrium premise. -/
theorem density [Nonempty X] {H p q : ℕ} (hq : 0 < q) (jobs : X → Finset I)
    (a : Fits (fun x => (jobs x).card) H)
    (freq : ∀ i, Fintype.card X * p ≤ (occurs jobs i).card * q) :
    2 ^ (Fintype.card I * p / q) ≤ H := by
  apply mean a
  have h := sum_le_sum (s := univ) fun i _ => freq i
  rw [sum_const,card_univ,smul_eq_mul,← sum_mul,incidences,
    mul_left_comm (Fintype.card I) (Fintype.card X)] at h
  apply (Nat.mul_le_mul_right_iff hq).mp
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans h

theorem variable_sites {jobs : X → Finset I} (k : ℕ)
    (a : Fits (fun x => (jobs x).card) (2^k))
    (freq : Fintype.card X * k ≤ ∑ i, (occurs jobs i).card) :
    ∀ x, (jobs x).card = k := by
  rw [incidences] at freq
  exact rigid a freq

end Distinctions.Observer.RenewalCut
