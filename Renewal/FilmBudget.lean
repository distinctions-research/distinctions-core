module

public import Film
public import Lifetime

@[expose] public section

/-!
# Replenishing an observable direction

A finite quadratic alternative to the entropy argument in CMII–III.
Use M equally weighted midpoints with N equally weighted half histories
each. Repetition permits rational weights. Store endpoint densities minus
one, in units of 1/L. Choose L clearing the conditional means as well.

Divide contrast by M N² L to get total variation D. Divide energy by
M N L² to get chi-square divergence. In these units the first half
of the window loses E, and 3 D² ≤ (1 - τ) E. Here τ is the probability
that three conditionally independent densities tie. This correction
retains information about atoms even after pooling different midpoints.
-/

namespace Film
open Seed

structure Row (N : Nat) where
  data : List Int
  count : data.length = N
  mean : Int
  centered : S data id = (N : Int) * mean

structure Window (M N : Nat) where
  rows : List (Row N)
  count : rows.length = M

variable {M N : Nat}

def Row.dev (r : Row N) (x : Int) := x - r.mean
def Row.rk (r : Row N) := rank r.data id
def Row.hits (r : Row N) := tied r.data id

theorem row_loss (r : Row N) :
    Q r.data r.dev = Q r.data id - (N : Int) * sq r.mean := by
  have h := Q_sub r.data id (fun _ => r.mean)
  have e : Q r.data (fun _ => r.mean) = (N : Int) * sq r.mean := by
    simp only [Q, sum_const, r.count]
  have k : pair r.data id (fun _ => r.mean) = (N : Int) * sq r.mean := by
    unfold pair
    rw [scalar_right, r.centered, Int.mul_assoc, sq]
  rw [e,k] at h
  change Q r.data r.dev = _ at h
  omega

theorem row_triangle (r : Row N) :
    3 * Q r.data r.rk + Q r.data r.hits = (N : Int) * (N * (N : Int)) := by
  have h := rank_second_moment r.data id
  rw [r.count] at h
  exact h

theorem row_contrast (r : Row N) :
    2 * pair r.data r.dev r.rk = gap r.data id :=
  rank_identity r.data id r.mean

def samples (rows : List (Row N)) : List (Row N × Int) :=
  rows.flatMap fun r => r.data.map (fun x => (r,x))

theorem append_ints (l r : List Int) : (l ++ r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih,Int.add_assoc]

theorem pool_sum (rows : List (Row N)) (f : Row N × Int → Int) :
    S (samples rows) f = S rows (fun r => S r.data (fun x => f (r,x))) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [samples,S,List.flatMap_cons,List.map_append,List.map_map,append_ints,
      List.map_cons,List.sum_cons,Function.comp_def] at ih ⊢
    rw [ih]

namespace Window
variable (w : Window M N)

def contrast := S w.rows (fun r => pair r.data r.dev r.rk)
def energy := S w.rows (fun r => Q r.data id)
def residual := S w.rows (fun r => (N : Int) * sq r.mean)
def loss := w.energy - w.residual
def collisions := S w.rows (fun r => Q r.data r.hits)
def ranks := S w.rows (fun r => Q r.data r.rk)
def scale (M N : Nat) := (M : Int) * (N * (N * (N : Int)))

theorem pooled_gap :
    2 * w.contrast = S w.rows (fun r => gap r.data id) := by
  unfold contrast
  rw [← sum_mul]
  simp only [row_contrast]

theorem pooled_moment :
    3 * w.ranks + w.collisions = scale M N := by
  unfold ranks collisions scale
  rw [← sum_mul,← sum_add]
  simp only [row_triangle,sum_const,w.count]

theorem pooled_cs :
    sq w.contrast ≤ w.loss * w.ranks := by
  have h := cs (samples w.rows) (fun z => z.1.dev z.2) (fun z => z.1.rk z.2)
  simp only [pair, Q, pool_sum] at h
  have e : S w.rows (fun r => Q r.data r.dev) = w.loss := by
    simp only [row_loss, sum_sub, loss, energy, residual]
  change sq w.contrast ≤ S w.rows (fun r => Q r.data r.dev) * w.ranks at h
  rwa [e] at h

theorem pooled_energy_nn : 0 ≤ w.energy := by
  have h := Q_nn (samples w.rows) (fun z => z.2)
  simp only [Q,pool_sum] at h
  exact h

theorem pooled_tie_nn : 0 ≤ w.collisions := by
  have h := Q_nn (samples w.rows) (fun z => z.1.hits z.2)
  simp only [Q,pool_sum] at h
  exact h

theorem pooled_loss_nn : 0 ≤ w.loss := by
  have h := Q_nn (samples w.rows) (fun z => z.1.dev z.2)
  simp only [Q,pool_sum] at h
  change 0 ≤ S w.rows (fun r => Q r.data r.dev) at h
  simp only [row_loss,sum_sub] at h
  exact h

/-- The tie correction is paid on the variance actually spent. -/
theorem atomic_bound :
    3 * sq w.contrast + w.collisions * w.loss ≤ scale M N * w.loss := by
  rw [← pooled_moment w,Int.add_mul,Int.mul_assoc]
  have h := w.pooled_cs
  rw [Int.mul_comm w.loss] at h
  omega

theorem movie_bound : 3 * sq w.contrast ≤ scale M N * w.loss := by
  have p := Int.mul_nonneg w.pooled_tie_nn w.pooled_loss_nn
  have h := w.atomic_bound
  omega

/-- Explicit samples before and after conditioning on the midpoint. -/
def initial := (samples w.rows).map Prod.snd
def smoothed := (samples w.rows).map (fun z => z.1.mean)

theorem initial_energy : Q w.initial id = w.energy := by
  simp only [initial,Q,energy,S,List.map_map,Function.comp_def,id_eq]
  exact pool_sum w.rows (fun z => sq z.2)

theorem smoothed_energy : Q w.smoothed id = w.residual := by
  have h := pool_sum w.rows (fun z => sq z.1.mean)
  simp only [sum_const,Row.count] at h
  simp only [smoothed,Q,S,List.map_map,Function.comp_def,id_eq]
  exact h

theorem sample_count : (w.initial.length : Int) = (M : Int) * N := by
  have h := pool_sum w.rows (fun _ => 1)
  simp only [sum_const, Row.count, w.count, Int.mul_one] at h
  rw [initial,List.length_map]
  exact h

/-- In units 1/L a past event of probability p bounds the original
density by K/L = 1/p. Subtract the baseline L before using this lemma. -/
theorem seed_cap (K L : Int) (balanced : S w.initial id = 0)
    (cap : ∀ x ∈ w.initial, 0 ≤ x + L ∧ x + L ≤ K) :
    w.energy ≤ ((M : Int) * N) * ((K-L)*L) := by
  have b : Q w.initial id ≤
      S w.initial (fun x => (K-2*L)*id x + (K-L)*L) := by
    apply sum_le
    intro x hx
    obtain ⟨lo,hi⟩ := cap x hx
    have p := Int.mul_nonneg (show 0 ≤ K-L-x by omega) lo
    simp only [Int.sub_mul,Int.mul_add,sq,id_eq,Int.mul_assoc] at p ⊢
    rw [Int.mul_comm x L] at p
    omega
  rw [initial_energy,sum_add,sum_mul,balanced,Int.mul_zero,Int.zero_add,sum_const,
      sample_count] at b
  exact b

end Window

/-- Between windows one may rearrange entries or replace groups by
their conditional means any finite number of times. -/
inductive Passive : List Int → List Int → Prop where
  | shuffle {xs ys} : xs.Perm ys → Passive xs ys
  | condition {m n} (w : Window m n) : Passive w.initial w.smoothed
  | chain {xs ys zs} : Passive xs ys → Passive ys zs → Passive xs zs

theorem energy_shuffle {xs ys : List Int} (p : xs.Perm ys) : Q xs id = Q ys id := by
  induction p with
  | nil => rfl
  | cons x h ih => simp only [Q,sum_cons] at ih ⊢; rw [ih]
  | swap a b xs => simp only [Q,sum_cons]; omega
  | trans h k ih ik => exact ih.trans ik

theorem passive_contraction {xs ys : List Int} (p : Passive xs ys) :
    Q ys id ≤ Q xs id := by
  induction p with
  | shuffle q => rw [energy_shuffle q]; exact Int.le_refl _
  | condition w =>
    rw [Window.initial_energy,Window.smoothed_energy]
    have h := w.pooled_loss_nn
    unfold Window.loss at h
    omega
  | chain _ _ ih ik => exact Int.le_trans ik ih

open Window
variable (W : Nat → Window M N)

/-- The part of a rise in quadratic divergence that cannot be supplied
by conditioning. This is an information balance, with no units of work. -/
def refill (t : Nat) := max 0 ((W (t+1)).energy - (W t).residual)

theorem passive_refill (t : Nat)
    (p : Passive (W t).smoothed (W (t+1)).initial) :
    refill W t = 0 := by
  have h := passive_contraction p
  rw [Window.initial_energy,Window.smoothed_energy] at h
  unfold refill
  omega

def charge (t : Nat) :=
  3 * sq (W t).contrast + (W t).collisions * (W t).loss

theorem scale_nonneg (m n : Nat) : 0 ≤ scale m n :=
  Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)))

theorem fresh_balance (t : Nat) :
    charge W t + scale M N * (W (t+1)).energy ≤
      scale M N * (W t).energy + scale M N * refill W t := by
  have b := (W t).atomic_bound
  have k := Int.mul_le_mul_of_nonneg_left
    (show (W (t+1)).energy - (W t).residual ≤ refill W t by unfold refill; omega)
    (scale_nonneg M N)
  unfold Window.loss at b
  simp only [Int.mul_sub] at b k
  unfold charge Window.loss
  simp only [Int.mul_sub]
  omega

/-- Finite disjoint films. The remaining reserve and all tie
corrections stay visible even if preparation happens between films. -/
theorem renewal_budget (n : Nat) :
    total (charge W) n + scale M N * (W n).energy ≤
      scale M N * ((W 0).energy + total (refill W) n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have b := fresh_balance W n
    rw [total,total]
    simp only [Int.mul_add] at ih ⊢
    omega

theorem contrast_burn (t : Nat) :
    3 * sq (W t).contrast ≤ charge W t := by
  have h := Int.mul_nonneg (W t).pooled_tie_nn (W t).pooled_loss_nn
  unfold charge
  omega

/-- Any fixed lower bound on squared contrast requires linear
replenishment after the initial reserve is exhausted. -/
theorem sustained_renewal (n : Nat) (b : Int)
    (readable : ∀ t, t < n → b ≤ sq (W t).contrast) :
    (n : Int) * (3*b) ≤ scale M N * ((W 0).energy + total (refill W) n) := by
  have low : total (fun _ => 3*b) n ≤ total (charge W) n := by
    apply total_le
    intro t ht
    have r := readable t ht
    have h := contrast_burn W t
    omega
  rw [total_const] at low
  have h := renewal_budget W n
  have k := Int.mul_nonneg (scale_nonneg M N) (W n).pooled_energy_nn
  omega

/-- In normalized variables, 3 Σ D² ≤ 1/p - 1. This is a
finite chi-square bound, weaker for rare seeds than the entropy result. -/
theorem finite_seed_budget (n : Nat) (K L : Int)
    (balanced : S (W 0).initial id = 0)
    (cap : ∀ x ∈ (W 0).initial, 0 ≤ x + L ∧ x + L ≤ K)
    (steps : ∀ t, t < n → Passive (W t).smoothed (W (t+1)).initial) :
    3 * total (fun t => sq (W t).contrast) n ≤
      scale M N * (((M : Int) * N) * ((K-L)*L)) := by
  have low := total_le (n := n) (fun t _ => contrast_burn W t)
  rw [total_mul] at low
  have upper := Int.mul_le_mul_of_nonneg_left ((W 0).seed_cap K L balanced cap)
    (scale_nonneg M N)
  have used := total_le (n := n) (g := fun _ => 0)
    (f := refill W) (fun t ht => by rw [passive_refill W t (steps t ht)]; exact Int.le_refl _)
  rw [total_const,Int.mul_zero] at used
  have no_gain := Int.mul_le_mul_of_nonneg_left used (scale_nonneg M N)
  rw [Int.mul_zero] at no_gain
  have h := renewal_budget W n
  rw [Int.mul_add] at h
  have k := Int.mul_nonneg (scale_nonneg M N) (W n).pooled_energy_nn
  omega

end Film
