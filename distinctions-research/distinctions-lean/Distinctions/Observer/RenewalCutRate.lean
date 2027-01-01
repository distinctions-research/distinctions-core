module

public import Distinctions.Observer.RenewalCut

@[expose] public section

/-!
# Capacity at repeated cuts

Count every old state once, without a probability law. The arithmetic
mean over a finite family of cuts is taken only for the lower bound.
A surviving request may be counted on several dates. That total is
occupancy in time, not the number of independently arriving jobs.
-/

namespace Distinctions.Observer.RenewalCut

open Finset

variable {T X : Type} [Fintype T] [Fintype X] {h : X → ℕ} {H : ℕ}

/-- Integer supporting line to the exponential through k and k+1. -/
theorem tangent (k n : ℕ) : 2^k * (n+1) ≤ 2^n + 2^k * k := by
  rcases le_or_gt k n with h | h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have grow : d+1 ≤ 2^d := by
      induction d with
      | zero => decide
      | succ d ih => rw [pow_succ]; omega
    rw [pow_add,add_assoc,mul_add]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left (2^k) grow) _).trans_eq (add_comm _ _)
  · exact (Nat.mul_le_mul_left _ (show n+1 ≤ k by omega)).trans (Nat.le_add_left _ _)

theorem supporting (a : Fits h H) (k : ℕ) :
    2^k * ((∑ x, h x) + Fintype.card X) ≤
      Fintype.card X * H + 2^k * (Fintype.card X * k) := by
  have ht := sum_le_sum (s := univ) (fun x _ => tangent k (h x))
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,
      smul_eq_mul,smul_eq_mul,mul_one,mul_left_comm (Fintype.card X) (2^k) k] at ht
  exact ht.trans (Nat.add_le_add_right a _)

/-- An integer mean of k independent unresolved bits per old
state requires at least 2^k available side states. -/
theorem mean [Nonempty X] (a : Fits h H) {k : ℕ}
    (hk : Fintype.card X * k ≤ ∑ x, h x) : 2^k ≤ H := by
  have ht := (Nat.mul_le_mul_left (2^k) (Nat.add_le_add_right hk (Fintype.card X))).trans
    (supporting a k)
  rw [mul_add,mul_comm (2^k) (Fintype.card X)] at ht
  apply (Nat.mul_le_mul_left_iff (Fintype.card_pos (α := X))).mp
  omega

/-- Pooling the counts gives a necessary condition. This implication
only adds inequalities. It never transfers space between dates. -/
theorem repeated {f : T → X → ℕ} (a : ∀ t, Fits (f t) H) :
    Fits (fun z : T × X => f z.1 z.2) H := by
  unfold Fits
  rw [Fintype.sum_prod_type,Fintype.card_prod,mul_assoc]
  have h := sum_le_sum (s := univ) (fun t _ => show ∑ x, 2^f t x ≤ Fintype.card X * H from a t)
  simpa only [sum_const,card_univ,smul_eq_mul] using h

theorem mean_over_time [Nonempty X] [Nonempty T] {f : T → X → ℕ} {k : ℕ}
    (a : ∀ t, Fits (f t) H)
    (hk : Fintype.card T * Fintype.card X * k ≤ ∑ t, ∑ x, f t x) :
    2^k ≤ H := by
  apply mean (repeated a)
  rw [Fintype.card_prod,Fintype.sum_prod_type]
  exact hk

theorem occupation {f : T → X → ℕ} {width : T → ℕ}
    (a : ∀ t, Fits (f t) (width t)) (k : ℕ) :
    (2^k-1) * (∑ t, (univ.filter fun x => k ≤ f t x).card) ≤
      (∑ t, (width t - 1)) * Fintype.card X := by
  rw [mul_sum,sum_mul]
  exact sum_le_sum (fun t _ => tail (a t) k)

omit [Fintype T] in
/-- In the full legal stock even an exceptional single occurrence
on one cut must be resolved or supplied with extra space. -/
theorem no_hidden {f : T → X → ℕ} (a : ∀ t, Coherent (f t) 1) :
    ∀ t x, f t x = 0 := fun t => (full_stock _).mp ((coherent_iff _ _).mp (a t))

/-- At an exact power of two, filling the mean budget forces
the same occupancy in every old state. -/
theorem rigid {k : ℕ} (a : Fits h (2^k))
    (hk : Fintype.card X * k ≤ ∑ x, h x) : ∀ x, h x = k := by
  have bound := supporting a k
  rw [mul_add,mul_comm (2^k) (Fintype.card X)] at bound
  have total : ∑ x, h x = Fintype.card X * k := by
    refine le_antisymm ?_ hk
    apply (Nat.mul_le_mul_left_iff (show 0 < 2^k by positivity)).mp
    omega
  have lo (x : X) : k ≤ h x := by
    by_contra hn
    have lt : 2^k * (h x + 1) < 2^h x + 2^k * k := by
      have hu := Nat.mul_le_mul_left (2^k) (show h x + 1 ≤ k by omega)
      have hp : 0 < 2^h x := by positivity
      omega
    have hl := sum_lt_sum (s := univ) (fun i _ => tangent k (h i)) ⟨x,mem_univ x,lt⟩
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,
      smul_eq_mul,smul_eq_mul,mul_one,mul_left_comm (Fintype.card X) (2^k) k,total,
      mul_add,mul_comm (2^k) (Fintype.card X)] at hl
    unfold Fits at a
    omega
  intro x
  refine le_antisymm ?_ (lo x)
  by_contra hn
  have hs := sum_lt_sum (s := univ) (fun i _ => lo i)
    ⟨x,mem_univ x,show k < h x by omega⟩
  rw [sum_const,card_univ,smul_eq_mul,total] at hs
  exact (lt_irrefl _ hs)

theorem rigid_over_time {f : T → X → ℕ} {k : ℕ}
    (a : ∀ t, Fits (f t) (2^k))
    (hk : Fintype.card T * Fintype.card X * k ≤ ∑ t, ∑ x, f t x) :
    ∀ t x, f t x = k := by
  intro t x
  exact rigid (repeated a) (by rw [Fintype.card_prod,Fintype.sum_prod_type]; exact hk) (t,x)

end Distinctions.Observer.RenewalCut
