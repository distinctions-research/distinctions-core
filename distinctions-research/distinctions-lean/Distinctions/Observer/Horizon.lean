module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Linarith

@[expose] public section

/- Number bands starting at 0 on the detector side. The last h k is
the encoder, *not* included in the total generator. No clock lattice,
tensor factorization or geometric locality is imposed in these identities. -/
namespace Distinctions.Observer.Horizon

open Finset
section
variable {A : Type*} [Ring A]

def bracket (x y : A) : A := x * y - y * x

def adPower (H B : A) : ℕ → A
  | 0 => B
  | n+1 => bracket H (adPower H B n)

/-- The one strictly outward chain of contacts. -/
def path (h : ℕ → A) (B : A) : ℕ → A
  | 0 => B
  | n+1 => bracket (h n) (path h B n)

theorem bracket_sum (h : ℕ → A) (k : ℕ) (x : A) :
    bracket (∑ i ∈ range k, h i) x = ∑ i ∈ range k, bracket (h i) x := by
  simp only [bracket, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

theorem commute_step (x y z : A) (hy : bracket x y = 0) (hz : bracket x z = 0) :
    bracket x (bracket y z) = 0 := by
  calc
    _ = bracket (bracket x y) z + bracket y (bracket x z) := by
      unfold bracket
      noncomm_ring
    _ = 0 := by rw [hy,hz]; simp [bracket]

theorem outside (h : ℕ → A) (B : A) {k : ℕ}
    (far : ∀ i j : ℕ, i+1 < j → j ≤ k → bracket (h j) (h i) = 0)
    (endpt : ∀ j : ℕ, 0 < j → j ≤ k → bracket (h j) B = 0)
    (n j : ℕ) (nj : n < j) (jk : j ≤ k) :
    bracket (h j) (adPower (∑ i ∈ range k, h i) B n) = 0 := by
  induction n generalizing j with
  | zero => exact endpt j nj jk
  | succ n ih =>
    rw [adPower, bracket_sum, bracket]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases a : n < i
    · rw [ih i a (Nat.le_of_lt (mem_range.mp hi))]
      simp
    · exact commute_step _ _ _ (far i j (by omega) jk) (ih j (by omega) jk)

/-- First possible nonvanishing nested commutator has exactly one ordered path. -/
theorem first_path (h : ℕ → A) (B : A) {k : ℕ}
    (far : ∀ i j : ℕ, i+1 < j → j ≤ k → bracket (h j) (h i) = 0)
    (endpt : ∀ j : ℕ, 0 < j → j ≤ k → bracket (h j) B = 0)
    (n : ℕ) (nk : n ≤ k) :
    bracket (h n) (adPower (∑ i ∈ range k, h i) B n) = path h B (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [adPower, bracket_sum, bracket, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem n (mem_range.mpr nk)]
    · rw [ih (by omega)]
      rfl
    · intro i hi diff
      rcases lt_or_gt_of_ne diff with hlt|hgt
      · exact commute_step _ _ _ (far i (n+1) (by omega) nk)
          (outside h B far endpt n (n+1) (by omega) nk)
      · rw [outside h B far endpt n i hgt (Nat.le_of_lt (mem_range.mp hi))]
        simp

/-- An arbitrarily fine family for the same generator kills all Taylor coefficients. -/
theorem all_scales (H B E : A)
    (cuts : ∀ k : ℕ, 0 < k → ∃ h : ℕ → A,
       H = ∑ i ∈ range k, h i ∧ E = h k ∧
       (∀ i j : ℕ, i+1 < j → j ≤ k → bracket (h j) (h i) = 0) ∧
       (∀ j : ℕ, 0 < j → j ≤ k → bracket (h j) B = 0)) (n : ℕ) :
    bracket E (adPower H B n) = 0 := by
  obtain ⟨h, rfl, rfl, far, endpt⟩ := cuts (n+1) (by omega)
  exact outside h B far endpt n (n+1) (by omega) le_rfl

end
section
variable {A : Type*} [NormedRing A]

theorem comm_norm (x y : A) : ‖bracket x y‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  calc
    _ ≤ ‖x*y‖ + ‖y*x‖ := norm_sub_le _ _
    _ ≤ ‖x‖ * ‖y‖ + ‖y‖ * ‖x‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

theorem centered_comm (h z y : A) (c : ℝ) (hc : 2*‖h-z‖ ≤ c)
    (hz : ∀ v : A, z * v = v * z) : ‖bracket h y‖ ≤ c * ‖y‖ := by
  have eq : bracket h y = bracket (h-z) y := by
    simp only [bracket, sub_mul, mul_sub, hz y]
    noncomm_ring
  rw [eq]
  exact (comm_norm _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

theorem path_norm (h z : ℕ → A) (d : ℕ → ℝ) (B : A) (k : ℕ)
    (hd : ∀ i < k, 2*‖h i-z i‖ ≤ d i)
    (hz : ∀ i < k, ∀ v : A, z i * v = v * z i) :
    ‖path h B k‖ ≤ (∏ i ∈ range k, d i) * ‖B‖ := by
  induction k with
  | zero => simp [path]
  | succ k ih =>
    rw [path, Finset.prod_range_succ, mul_comm _ (d k), mul_assoc]
    refine (centered_comm _ _ _ _ (hd k (by omega)) (hz k (by omega))).trans ?_
    exact mul_le_mul_of_nonneg_left
      (ih (fun i hi => hd i (by omega)) (fun i hi => hz i (by omega)))
      (le_trans (by positivity) (hd k (by omega)))

end

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Prefix flow starting at the receiver. The h_i are skew generators (i times
the measured Hamiltonians in the complex setting). u and v are the forward and
inverse propagators. The assumptions stop at their ordinary differential
equations, their inverses, and preservation of the norm under conjugation. -/
structure Flow (h : ℕ → A) where
  u : ℕ → ℝ → A
  v : ℕ → ℝ → A
  startU : ∀ n, u n 0 = 1
  startV : ∀ n, v n 0 = 1
  uv : ∀ n t, u n t * v n t = 1
  vu : ∀ n t, v n t * u n t = 1
  iso : ∀ n t x, ‖v n t * x * u n t‖ = ‖x‖
  du : ∀ n t, HasDerivAt (u n) ((∑ i ∈ range n, h i)*u n t) t
  dv : ∀ n t, HasDerivAt (v n) (-(v n t * (∑ i ∈ range n, h i))) t

variable {h : ℕ → A} (F : Flow h)

def evolve (B : A) (n : ℕ) (t : ℝ) : A := F.u n t * B * F.v n t

theorem evolve_deriv (B : A) (n : ℕ) (t : ℝ) :
    HasDerivAt (evolve F B n)
      (bracket (∑ i ∈ range n, h i) (evolve F B n t)) t := by
  unfold evolve bracket
  convert ((F.du n t).mul_const B).mul (F.dv n t) using 1
  noncomm_ring

theorem conjugated_deriv (f : ℝ → A) (n : ℕ) (t : ℝ) (y : A)
    (hf : HasDerivAt f y t) :
    HasDerivAt (fun x => F.v n x * f x * F.u n x)
      (F.v n t * (y - bracket (∑ i ∈ range n, h i) (f t)) * F.u n t) t := by
  unfold bracket
  convert ((F.dv n t).mul hf).mul (F.du n t) using 1
  noncomm_ring

theorem fixed_of_commute (x : A) (n : ℕ)
    (hx : ∀ i < n, bracket x (h i) = 0) (t : ℝ) :
    F.v n t * x * F.u n t = x := by
  have hx' : bracket (∑ i ∈ range n, h i) x = 0 := by
    rw [bracket_sum]
    apply Finset.sum_eq_zero
    intro i hi
    exact sub_eq_zero.mpr (sub_eq_zero.mp (hx i (mem_range.mp hi))).symm
  have hd (s : ℝ) :
      HasDerivAt (fun a => F.v n a * x * F.u n a) 0 s := by
    simpa [hx'] using conjugated_deriv F (fun _ => x) n s 0 (hasDerivAt_const s x)
  have eq := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [F.startU,F.startV] using eq

theorem comm_evolve (x B : A) (n : ℕ)
    (hx : ∀ i < n, bracket x (h i) = 0)
    (hb : bracket x B = 0) (t : ℝ) :
    bracket x (evolve F B n t) = 0 := by
  have eq := fixed_of_commute F x n hx t
  have hu : x * F.u n t = F.u n t * x := by
    have step := congrArg (fun a => F.u n t * a) eq
    simpa [← mul_assoc,F.uv] using step
  have hv : F.v n t * x = x * F.v n t := by
    have step := congrArg (fun a => a * F.v n t) eq
    simpa [mul_assoc,F.uv] using step
  unfold bracket evolve
  apply sub_eq_zero.mpr
  rw [← mul_assoc x, ← mul_assoc x, hu, mul_assoc (F.u n t) x,
      sub_eq_zero.mp hb, mul_assoc, mul_assoc B, ← hv]
  simp only [mul_assoc]

def diff (B : A) (n : ℕ) (t : ℝ) : A :=
  F.v (n+1) t * evolve F B n t * F.u (n+1) t - B

theorem diff_deriv (B : A) (n : ℕ) (t : ℝ) :
    HasDerivAt (diff F B n)
      (F.v (n+1) t * (-bracket (h n) (evolve F B n t)) * F.u (n+1) t) t := by
  unfold diff
  convert (conjugated_deriv F (evolve F B n) (n+1) t _
    (evolve_deriv F B n t)).sub_const B using 1
  rw [sum_range_succ]
  unfold bracket
  noncomm_ring

theorem diff_norm (B : A) (n : ℕ) (t : ℝ) :
    ‖diff F B n t‖ = ‖evolve F B n t - evolve F B (n+1) t‖ := by
  rw [← F.iso (n+1) t (evolve F B n t - evolve F B (n+1) t)]
  have inv : F.v (n+1) t * evolve F B (n+1) t * F.u (n+1) t = B := by
    unfold evolve
    rw [← mul_assoc (F.v (n+1) t), ← mul_assoc (F.v (n+1) t),
        F.vu, one_mul, mul_assoc B, F.vu, mul_one]
  unfold diff
  rw [mul_sub, sub_mul, inv]

end

section
/-- The exact iterated positive majorant, counting from the receiving end. -/
noncomputable def envelope (d : ℕ → ℝ) (C : ℝ) (n : ℕ) (t : ℝ) :=
  (∏ i ∈ range n, d i) * C * t^n / (n.factorial : ℝ)

theorem envelope_deriv (d : ℕ → ℝ) (C : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (envelope d C (n+1)) (d n * envelope d C n t) t := by
  unfold envelope
  convert ((hasDerivAt_pow (n+1) t).const_mul
    ((∏ i ∈ range (n+1), d i) * C)).div_const ((n+1).factorial : ℝ) using 1
  rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.add_sub_cancel]
  have hn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  field_simp
  ring

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {h : ℕ → A}
variable (F : Flow h)

theorem step_estimate (B : A) (n : ℕ) (d : ℕ → ℝ)
    (H : ∀ t : ℝ, 0 ≤ t →
      ‖bracket (h n) (evolve F B n t)‖ ≤ d n * envelope d ‖B‖ n t)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖evolve F B n t - evolve F B (n+1) t‖ ≤ envelope d ‖B‖ (n+1) t := by
  rw [← diff_norm]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := diff F B n) (a := 0) (b := t)
    (fun x _ => (diff_deriv F B n x).continuousAt.continuousWithinAt)
    (fun x _ => (diff_deriv F B n x).hasDerivWithinAt)
    ?_ (envelope_deriv d ‖B‖ n) ?_ ⟨ht,le_rfl⟩
  · simp [diff,evolve,F.startU,F.startV,envelope]
  · intro x hx
    rw [F.iso,norm_neg]
    exact H x hx.1

theorem prefix_norm (B : A) (n : ℕ) (t : ℝ) :
    ‖evolve F B n t‖ = ‖B‖ := by
  rw [← F.iso n t (evolve F B n t)]
  unfold evolve
  rw [← mul_assoc (F.v n t), ← mul_assoc (F.v n t),
      F.vu, one_mul, mul_assoc B, F.vu, mul_one]

/-- Bound the difference between extending the flow by one further band and
omitting that band. All nonadjacent tests are on the time-zero generators. -/
theorem cone_estimate (B : A) (k : ℕ) (z : ℕ → A) (d : ℕ → ℝ)
    (far : ∀ i j : ℕ, i+1 < j → j ≤ k → bracket (h j) (h i) = 0)
    (endpt : ∀ j : ℕ, 0 < j → j ≤ k → bracket (h j) B = 0)
    (width : ∀ i ≤ k, 2*‖h i-z i‖ ≤ d i)
    (central : ∀ i ≤ k, ∀ v : A, z i * v = v * z i)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖evolve F B k t - evolve F B (k+1) t‖ ≤ envelope d ‖B‖ (k+1) t := by
  induction k generalizing t with
  | zero =>
    apply step_estimate F B 0 d _ t ht
    intro s _
    have h0 := centered_comm (h 0) _ (evolve F B 0 s) _ (width 0 le_rfl)
      (central 0 le_rfl)
    simpa [envelope,prefix_norm] using h0
  | succ k ih =>
    apply step_estimate F B (k+1) d _ t ht
    intro s hs
    have cut := comm_evolve F (h (k+1)) B k
      (fun i hi => far i (k+1) (by omega) le_rfl) (endpt _ (by omega) le_rfl) s
    have eq : bracket (h (k+1)) (evolve F B (k+1) s) =
        bracket (h (k+1)) (evolve F B (k+1) s - evolve F B k s) := by
      have aux (a b c : A) : bracket a (b-c) = bracket a b - bracket a c := by
        unfold bracket
        noncomm_ring
      rw [aux,cut,sub_zero]
    rw [eq]
    refine (centered_comm _ _ _ _ (width _ le_rfl) (central _ le_rfl)).trans ?_
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left
      (ih (fun i j hij hj => far i j hij (by omega))
        (fun j hj hjk => endpt j hj (by omega))
        (fun i hi => width i (by omega))
        (fun i hi => central i (by omega)) s hs)
      ((show 0 ≤ 2*‖h (k+1)-z (k+1)‖ by positivity).trans (width _ le_rfl))

end

theorem width_product (d : ℕ → ℝ) (k : ℕ) (hk : 0 < k)
    (hd : ∀ i < k, 0 ≤ d i) :
    (∏ i ∈ range k, d i) ≤ ((∑ i ∈ range k, d i) / k)^k := by
  have hn : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have gp : 0 ≤ ∏ i ∈ range k, d i := prod_nonneg (fun i hi => hd i (mem_range.mp hi))
  have gm := Real.geom_mean_le_arith_mean (range k) (fun _ => (1:ℝ)) d
    (fun _ _ => zero_le_one) (by simpa using hn)
    (fun i hi => hd i (mem_range.mp hi))
  simp only [Real.rpow_one,one_mul,sum_const,card_range,nsmul_eq_mul,mul_one] at gm
  have p := pow_le_pow_left₀ (Real.rpow_nonneg gp _) gm k
  rwa [Real.rpow_inv_natCast_pow gp hk.ne'] at p

theorem envelope_quadratic (d : ℕ → ℝ) (k : ℕ) (hk : 0 < k)
    (hd : ∀ i < k, 0 ≤ d i) (C t : ℝ) (hc : 0 ≤ C) (ht : 0 ≤ t) :
    envelope d C k t ≤ C*(Real.exp 1*t*(∑ i ∈ range k, d i)/(k:ℝ)^2)^k := by
  have hn : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn' : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsum : 0 ≤ ∑ i ∈ range k, d i := sum_nonneg (fun i hi => hd i (mem_range.mp hi))
  have fact : (k:ℝ)^k / k.factorial ≤ Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp _ hn.le k
  set S := ∑ i ∈ range k, d i
  unfold envelope
  calc
    _ ≤ (S/k)^k * C * t^k / (k.factorial : ℝ) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (width_product d k hk hd) hc) (pow_nonneg ht _)) hn'.le
    _ = (C*t^k*S^k / ((k:ℝ)^k)^2) * ((k:ℝ)^k / k.factorial) := by
      rw [div_pow]
      field_simp
      ring
    _ ≤ (C*t^k*S^k / ((k:ℝ)^k)^2) * (Real.exp 1 ^ k) :=
      mul_le_mul_of_nonneg_left fact (by positivity)
    _ = _ := by
      rw [div_pow, mul_pow, mul_pow, pow_right_comm (k:ℝ) 2 k]
      ring

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {h : ℕ → A}
variable (F : Flow h)

/-- A general encoder test. The endpoint E is only an encoder operator,
not one of the k physical bands. It may be a norm-one unitary. -/
theorem encoder_estimate (B E : A) (k : ℕ) (hk : 0 < k) (z : ℕ → A) (d : ℕ → ℝ)
    (far : ∀ i j : ℕ, i+1 < j → j < k → bracket (h j) (h i) = 0)
    (endpt : ∀ j : ℕ, 0 < j → j < k → bracket (h j) B = 0)
    (encfar : ∀ i : ℕ, i+1 < k → bracket E (h i) = 0)
    (encB : bracket E B = 0)
    (width : ∀ i < k, 2*‖h i-z i‖ ≤ d i)
    (central : ∀ i < k, ∀ v : A, z i * v = v * z i)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖bracket E (evolve F B k t)‖ ≤ 2 * ‖E‖ * envelope d ‖B‖ k t := by
  cases k with
  | zero => omega
  | succ n =>
    have cut := comm_evolve F E B n
      (fun i hi => encfar i (by omega)) encB t
    have eq : bracket E (evolve F B (n+1) t) =
        bracket E (evolve F B (n+1) t - evolve F B n t) := by
      have aux (a b c : A) : bracket a (b-c) = bracket a b - bracket a c := by
        unfold bracket
        noncomm_ring
      rw [aux,cut,sub_zero]
    rw [eq]
    refine (comm_norm _ _).trans ?_
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left
      (cone_estimate F B n z d
        (fun i j hij hj => far i j hij (by omega))
        (fun j hj hjn => endpt j hj (by omega))
        (fun i hi => width i (by omega))
        (fun i hi => central i (by omega)) t ht) (by positivity)

/-- With B a centered yes/no test of norm at most 1/2 and endpoint E
of norm at most one, the commutator is bounded by a k-th power with k²
in the denominator. This theorem assumes no finite-time locality premise. -/
theorem quadratic_bound (B E : A) (k : ℕ) (hk : 0 < k) (z : ℕ → A) (d : ℕ → ℝ)
    (far : ∀ i j : ℕ, i+1 < j → j < k → bracket (h j) (h i) = 0)
    (endpt : ∀ j : ℕ, 0 < j → j < k → bracket (h j) B = 0)
    (encfar : ∀ i : ℕ, i+1 < k → bracket E (h i) = 0)
    (encB : bracket E B = 0)
    (width : ∀ i < k, 2*‖h i-z i‖ ≤ d i)
    (central : ∀ i < k, ∀ v : A, z i * v = v * z i)
    (test : 2 * ‖B‖ ≤ 1) (enc : ‖E‖ ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖bracket E (evolve F B k t)‖ ≤
        (Real.exp 1*t*(∑ i ∈ range k, d i)/(k:ℝ)^2)^k := by
  have hd (i) (hi : i < k) : 0 ≤ d i :=
    (show 0 ≤ 2*‖h i-z i‖ by positivity).trans (width i hi)
  have hs : 0 ≤ ∑ i ∈ range k, d i := sum_nonneg (fun i hi => hd i (mem_range.mp hi))
  refine (encoder_estimate F B E k hk z d far endpt encfar encB width central t ht).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (envelope_quadratic d k hk hd ‖B‖ t (norm_nonneg _) ht)
    (show 0 ≤ 2 * ‖E‖ by positivity)).trans ?_
  rw [← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right enc (norm_nonneg B)]
end

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Taylor remainder estimate for a bounded derivative tower, derived by the
mean-value comparison from differentiability and the time-zero data. -/
theorem tower_bound (g : ℕ → ℝ → A) (C R : ℝ)
    (hg : ∀ i t, HasDerivAt (g i) (g (i+1) t) t)
    (at0 : ∀ i, g i 0 = 0) (bound : ∀ i t, ‖g i t‖ ≤ C * R^i)
    (n m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖g m t‖ ≤ envelope (fun _ => 1) (C * R^(m+n)) n t := by
  induction n generalizing m t with
  | zero => simpa [envelope] using bound m t
  | succ n ih =>
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := g m) (f' := g (m+1)) (a := 0) (b := t)
      (fun x _ => (hg m x).continuousAt.continuousWithinAt)
      (fun x _ => (hg m x).hasDerivWithinAt)
      ?_ (envelope_deriv (fun _ => 1) (C * R^(m+(n+1))) n) ?_ ⟨ht,le_rfl⟩
    · simp [at0,envelope]
    · intro x hx
      rw [one_mul, show m+(n+1) = m+1+n by omega]
      exact ih (m+1) x hx.1

theorem tower_zero (g : ℕ → ℝ → A) (C R : ℝ) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (hg : ∀ i t, HasDerivAt (g i) (g (i+1) t) t)
    (at0 : ∀ i, g i 0 = 0) (bound : ∀ i t, ‖g i t‖ ≤ C * R^i)
    (t : ℝ) (ht : 0 ≤ t) : g 0 t = 0 := by
  have tend := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)
  have lim := tend.mul_const (C * Real.exp (2*R*t))
  rw [zero_mul] at lim
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto' lim
  intro n
  refine (tower_bound g C R hg at0 bound n 0 t ht).trans ?_
  calc
    _ = ((1:ℝ)/2)^n * (C * ((2*R*t)^n / n.factorial)) := by
      simp only [envelope, Finset.prod_const_one, one_mul, Nat.zero_add]
      rw [div_pow,one_pow,mul_pow,mul_pow]
      field_simp
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) n) hc)
        (by positivity)

variable {h : ℕ → A} (F : Flow h)

theorem ad_deriv (B : A) (k i : ℕ) (t : ℝ) :
    HasDerivAt (fun s => adPower (∑ j ∈ range k, h j) (evolve F B k s) i)
      (adPower (∑ j ∈ range k, h j) (evolve F B k t) (i+1)) t := by
  induction i with
  | zero => exact evolve_deriv F B k t
  | succ i ih =>
    exact (ih.const_mul (∑ j ∈ range k, h j)).sub (ih.mul_const (∑ j ∈ range k, h j))

omit [NormedAlgebra ℝ A] in
theorem ad_norm (H B : A) (i : ℕ) : ‖adPower H B i‖ ≤ (2*‖H‖)^i * ‖B‖ := by
  induction i with
  | zero => simp [adPower]
  | succ i ih =>
    rw [adPower,pow_succ',mul_assoc]
    exact (comm_norm _ _).trans (mul_le_mul_of_nonneg_left ih (by positivity))

/-- Arbitrarily fine compatible cuts force exact absence of signaling at
every nonnegative time, with no uniform bound on individual band widths.
Only the *same* total generator is used in the evolution. -/
theorem refinement_blocks (B E : A) (m : ℕ)
    (cuts : ∀ k : ℕ, 0 < k → ∃ x : ℕ → A,
       (∑ i ∈ range m, h i) = ∑ i ∈ range k, x i ∧ E = x k ∧
       (∀ i j : ℕ, i+1 < j → j ≤ k → bracket (x j) (x i) = 0) ∧
       (∀ j : ℕ, 0 < j → j ≤ k → bracket (x j) B = 0))
    (t : ℝ) (ht : 0 ≤ t) : bracket E (evolve F B m t) = 0 := by
  let H := ∑ i ∈ range m, h i
  let g : ℕ → ℝ → A := fun i s => bracket E (adPower H (evolve F B m s) i)
  have hg (i : ℕ) (s : ℝ) : HasDerivAt (g i) (g (i+1) s) s :=
    ((ad_deriv F B m i s).const_mul E).sub ((ad_deriv F B m i s).mul_const E)
  have at0 (i : ℕ) : g i 0 = 0 := by
    simp only [g, evolve, F.startU, F.startV, one_mul, mul_one]
    exact all_scales H B E cuts i
  have bound (i : ℕ) (s : ℝ) : ‖g i s‖ ≤ 2*‖E‖*‖B‖ * (2*‖H‖)^i := by
    refine (comm_norm E _).trans ?_
    refine (mul_le_mul_of_nonneg_left (ad_norm H (evolve F B m s) i)
      (show 0 ≤ 2*‖E‖ by positivity)).trans ?_
    rw [prefix_norm]
    exact le_of_eq (by ring)
  exact tower_zero g _ _ (by positivity) (by positivity) hg at0 bound t ht

end

section
variable {A : Type*} [NormedRing A]

/-- Once the averaged curvature is written as a weighted sum of squared
defects, zero work certifies every off-neighbour commutator. The norm below
may be any definite defect detector, including Hilbert-Schmidt norm. -/
theorem work_to_cuts (h : ℕ → A) (k : ℕ) (p : ℕ → ℕ → ℝ) (score : A → ℝ)
    (faithful : ∀ x, score x = 0 → x = 0)
    (pos : ∀ i j, 0 ≤ p i j)
    (support : ∀ i j : ℕ, i+1 < j → j < k → 0 < p i j)
    (work : (∑ j ∈ range k, ∑ i ∈ range k, p i j * score (bracket (h j) (h i)) ^ 2) = 0)
    (i j : ℕ) (ij : i+1 < j) (jk : j < k) : bracket (h j) (h i) = 0 := by
  let f := fun a b => p a b * score (bracket (h b) (h a)) ^ 2
  have hp (a b) : 0 ≤ f a b := mul_nonneg (pos a b) (sq_nonneg _)
  have h1 : f i j ≤ ∑ a ∈ range k, f a j :=
    single_le_sum (f := fun a => f a j) (fun a _ => hp a j) (mem_range.mpr (by omega))
  have h2 : (∑ a ∈ range k, f a j) ≤ ∑ b ∈ range k, ∑ a ∈ range k, f a b :=
    single_le_sum (f := fun b => ∑ a ∈ range k, f a b)
      (fun b _ => sum_nonneg (fun a _ => hp a b)) (mem_range.mpr jk)
  have hz : f i j = 0 := le_antisymm ((h1.trans h2).trans work.le) (hp _ _)
  exact faithful _ (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (support i j ij jk).ne'))

/-- A contractive scalar test on two encodings is bounded by their commutator. -/
theorem verdict (B E V : A) (readout : A → ℝ)
    (stable : ∀ x y, |readout x - readout y| ≤ ‖x-y‖)
    (cancel : V * E = 1) (hv : ‖V‖ ≤ 1) :
    |readout B - readout (V * B * E)| ≤ ‖bracket E B‖ := by
  have eq : B - V * B * E = V * bracket E B := by
    rw [bracket, mul_sub, ← mul_assoc V E, cancel, one_mul, mul_assoc]
  refine (stable _ _).trans ?_
  rw [eq]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hv)

variable [NormedAlgebra ℝ A] {h : ℕ → A} (F : Flow h)

/-- Full implication from a vanishing squared work statistic, endpoint
tests and band widths to a bound on the change of a scalar verdict. -/
theorem work_cone (B E V : A) (k : ℕ) (hk : 0 < k) (z : ℕ → A) (d : ℕ → ℝ)
    (p : ℕ → ℕ → ℝ) (score : A → ℝ) (faithful : ∀ x, score x = 0 → x = 0)
    (pos : ∀ i j, 0 ≤ p i j)
    (support : ∀ i j : ℕ, i+1 < j → j < k → 0 < p i j)
    (work : (∑ j ∈ range k, ∑ i ∈ range k, p i j * score (bracket (h j) (h i)) ^ 2) = 0)
    (endpt : ∀ j : ℕ, 0 < j → j < k → bracket (h j) B = 0)
    (encfar : ∀ i : ℕ, i+1 < k → bracket E (h i) = 0)
    (encB : bracket E B = 0)
    (width : ∀ i < k, 2*‖h i-z i‖ ≤ d i)
    (central : ∀ i < k, ∀ v : A, z i * v = v * z i)
    (test : 2 * ‖B‖ ≤ 1) (enc : ‖E‖ ≤ 1)
    (readout : A → ℝ) (stable : ∀ x y, |readout x - readout y| ≤ ‖x-y‖)
    (cancel : V * E = 1) (hv : ‖V‖ ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    |readout (evolve F B k t) - readout (V * evolve F B k t * E)| ≤
        (Real.exp 1*t*(∑ i ∈ range k, d i)/(k:ℝ)^2)^k := by
  exact (verdict _ E V readout stable cancel hv).trans
    (quadratic_bound F B E k hk z d (work_to_cuts h k p score faithful pos support work)
      endpt encfar encB width central test enc t ht)
end
end Distinctions.Observer.Horizon
