module

public import Std

@[expose] public section

/-!
# A weighted divergence estimate for the two-norm flow law

This file verifies a pointwise algebraic step in the convergence argument
for multi-commodity Physarum. It works with exact scaled integers, including
nonnegative capacities and a comparator that may have zero coordinates.

Let S > 0 be a common denominator for c, x, y, z and the components of
the comparator flow and normalized potential drop. Each field stores its
numerator. The response w is twice S² times (z^μ - 1)/μ in physical units.
Consequently cost, energy and aim below are measured in S⁴ units, and
drift stores twice S⁴ times the derivative of the proposed divergence.

Only the algebra is formalized. Identification
of the drift by calculus, arbitrary real norms and powers,
ODE existence, continuity and convergence remain outside this file.
-/

namespace Physarum

private theorem square (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg h' h'

/-! ## Euclidean inner products, with one pair per commodity -/

/-- Each entry records comparator flow, normalized potential drop and
the commodity index. Signs of the first two fields are unrestricted. -/
abbrev Component := Int × Int × Nat
abbrev Row := List Component

def xx : Row → Int
  | [] => 0
  | (x,_) :: xs => x*x + xx xs

def yy : Row → Int
  | [] => 0
  | (_,y,_) :: xs => y*y + yy xs

def dot : Row → Int
  | [] => 0
  | (x,y,_) :: xs => x*y + dot xs

private theorem yy_nonneg (v : Row) : 0 ≤ yy v := by
  induction v with
  | nil => exact Int.le_refl _
  | cons a v ih => exact Int.add_nonneg (square a.2.1) ih

private theorem zero_dot (v : Row) (h : yy v = 0) : dot v = 0 := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rcases a with ⟨x,y,j⟩
    rw [yy] at h
    have := yy_nonneg v
    have hs := square y
    have he : y * y = 0 := by omega
    have hy : y = 0 := by rcases Int.mul_eq_zero.mp he with h | h <;> exact h
    simp [dot, hy, ih (by omega)]

private theorem residual (a b : Int) (v : Row) :
    0 ≤ a*a*xx v - a*b*dot v - a*b*dot v + b*b*yy v := by
  induction v with
  | nil => simp [xx, yy, dot]
  | cons e v ih =>
    rcases e with ⟨x,y,j⟩
    have h := square (a*x-b*y)
    simp only [xx, yy, dot, Int.sub_mul, Int.mul_sub, Int.mul_add,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at h ih ⊢
    omega

theorem cauchy_square (v : Row) : dot v * dot v ≤ xx v * yy v := by
  have hy := yy_nonneg v
  by_cases he : yy v = 0
  · rw [zero_dot v he, he, Int.mul_zero, Int.mul_zero]
    exact Int.le_refl _
  · apply Int.le_of_mul_le_mul_left _ (show 0 < yy v by omega)
    have h := residual (yy v) (dot v) v
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at h ⊢
    omega

theorem cauchy (v : Row) {y z : Int} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hn : xx v = y*y) (hm : yy v = z*z) : dot v ≤ y*z := by
  have h := cauchy_square v
  rw [hn, hm] at h
  have he : y*y*(z*z) = y*z*(y*z) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [he] at h
  by_cases ht : dot v ≤ y*z
  · exact ht
  · have := Int.mul_self_lt_mul_self (Int.mul_nonneg hy hz) (show y*z < dot v by omega)
    omega

/-! ## Scalar support bounds -/

def linear (S z : Int) := S * (z-S) + S * (z-S)
def quadratic (S z : Int) := z*z - S*S

def Supports (S z w : Int) : Prop := linear S z ≤ w ∧ w ≤ quadratic S z

theorem tangent (S z : Int) : linear S z ≤ quadratic S z := by
  have h := square (z-S)
  simp only [linear, quadratic, Int.sub_mul, Int.mul_sub, Int.mul_comm] at h ⊢
  omega

theorem linear_support (S z : Int) : Supports S z (linear S z) :=
  ⟨Int.le_refl _, tangent S z⟩

theorem quadratic_support (S z : Int) : Supports S z (quadratic S z) :=
  ⟨tangent S z, Int.le_refl _⟩

/-- The two endpoints may be blended independently on each edge. -/
theorem blend_support {S z w a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a+b)
    (he : (a+b)*w = a*linear S z + b*quadratic S z) :
    Supports S z w := by
  have ht := tangent S z
  constructor
  · apply Int.le_of_mul_le_mul_left _ hp
    rw [he, Int.add_mul]
    exact Int.add_le_add (Int.le_refl _) (Int.mul_le_mul_of_nonneg_left ht hb)
  · apply Int.le_of_mul_le_mul_left _ hp
    rw [he, Int.add_mul]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left ht ha) (Int.le_refl _)

/-! ## Network totals -/

structure Edge where
  index : Nat
  c : Int
  x : Int
  y : Int
  z : Int
  row : Row
  hc : 0 ≤ c
  hx : 0 ≤ x
  hy : 0 ≤ y
  hz : 0 ≤ z
  comparator : xx row = y*y
  drop : yy row = z*z

variable {S : Int}

def cost (S : Int) (e : Edge) := e.c * e.x * S * S
def energy (e : Edge) := e.c * e.x * (e.z * e.z)
def aim (S : Int) (e : Edge) := e.c * e.y * S * S
def work (S : Int) (e : Edge) := e.c * S * dot e.row
def dual (S : Int) (e : Edge) := e.c * S * (e.y * e.z)
def drift (w : Edge → Int) (e : Edge) := e.c * (e.x - e.y) * w e

theorem work_le_dual (hS : 0 < S) (e : Edge) : work S e ≤ dual S e :=
  Int.mul_le_mul_of_nonneg_left (cauchy e.row e.hy e.hz e.comparator e.drop)
    (Int.mul_nonneg e.hc (by omega))

/-- The row estimate keeps both the support-function and Cauchy slack. -/
theorem row_drift (hS : 0 < S) (w : Edge → Int) (e : Edge)
    (hw : Supports S e.z (w e)) :
    drift w e + cost S e + work S e + work S e ≤
      energy e + aim S e + aim S e := by
  have x := Int.mul_le_mul_of_nonneg_left hw.2 (Int.mul_nonneg e.hc e.hx)
  have y := Int.mul_le_mul_of_nonneg_left hw.1 (Int.mul_nonneg e.hc e.hy)
  have t := work_le_dual hS e
  simp only [drift, cost, work, dual, energy, aim, linear, quadratic, Int.mul_sub,
    Int.sub_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at x y t ⊢
  omega

def total {α : Type} (xs : List α) (f : α → Int) := (xs.map f).sum

theorem total_cons {α : Type} (a : α) (xs : List α) (f : α → Int) :
    total (a::xs) f = f a + total xs f := by simp [total]

theorem sum_drift (hS : 0 < S) (w : Edge → Int) (es : List Edge)
    (hw : ∀ e ∈ es, Supports S e.z (w e)) :
    total es (drift w) + total es (cost S) + total es (work S) + total es (work S) ≤
      total es energy + total es (aim S) + total es (aim S) := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    have h := row_drift hS w e (hw e (by simp))
    have t := ih (fun i hi => hw i (List.mem_cons_of_mem _ hi))
    simp only [total_cons]
    omega

/-- After dividing by 2 S⁴, this is D' + (C+E)/2 ≤ comparator cost.
An optimal comparator gives OPT on the right, but optimality is unnecessary. -/
theorem weighted_divergence (hS : 0 < S) (w : Edge → Int) (es : List Edge)
    (hw : ∀ e ∈ es, Supports S e.z (w e))
    (balance : total es (work S) = total es energy) :
    total es (drift w) + total es (cost S) + total es energy ≤
      2 * total es (aim S) := by
  have h := sum_drift hS w es hw
  omega

/-- Every edge chooses the linear or quadratic response separately. -/
theorem endpoint_laws (hS : 0 < S) (es : List Edge) (useLinear : Edge → Bool)
    (balance : total es (work S) = total es energy) :
    total es (drift (fun e => if useLinear e then linear S e.z else quadratic S e.z))
      + total es (cost S) + total es energy ≤ 2 * total es (aim S) := by
  apply weighted_divergence hS _ _ _ balance
  intro e _
  cases useLinear e
  · exact quadratic_support S e.z
  · exact linear_support S e.z

/-! ## Discharging the work identity from linear constraints

Flatten the commodity equations into one matrix, with columns indexed
by edge and commodity. For the usual network, each commodity has its
own copy of A. If the integer matrix and potential vector are scaled by
S, the transpose equation reads AᵀP = c·u. The difference between the
comparator and current flows has numerator S·q - x·u at scale S².
Only equality of their demands is required, including at zero demand.
-/

variable {α β : Type}

private theorem total_add (xs : List α) (f g : α → Int) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [total_cons, ih]; omega

private theorem total_zero (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [total_cons, ih, Int.zero_add]

private theorem total_mul (xs : List α) (f : α → Int) (v : Int) :
    total xs (fun i => f i * v) = total xs f * v := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => rw [total_cons, ih, total_cons, Int.add_mul]

private theorem total_congr (xs : List α) (f g : α → Int)
    (h : ∀ i ∈ xs, f i = g i) : total xs f = total xs g :=
  congrArg List.sum (List.map_congr_left h)

private theorem exchange (xs : List α) (ys : List β) (f : α → β → Int) :
    total xs (fun i => total ys (f i)) =
    total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil => simp only [show ∀ g : α → Int, total [] g = 0 by intro; rfl, total_zero]
  | cons i xs ih =>
    rw [total_cons, ih]
    simp only [total_cons]
    exact (total_add ys (f i) _).symm

/-- If a flow difference is in the kernel of A, its pairing with a
potential gradient is zero. Both index sets and the matrix are arbitrary. -/
theorem orthogonal (rows : List α) (cols : List β) (a : α → β → Int)
    (p : α → Int) (r g : β → Int)
    (gradient : ∀ j ∈ cols, total rows (fun i => a i j * p i) = g j)
    (feasible : ∀ i ∈ rows, total cols (fun j => a i j * r j) = 0) :
    total cols (fun j => g j * r j) = 0 := by
  calc
    _ = total cols (fun j => total rows (fun i => a i j * r j * p i)) := by
      apply total_congr
      intro j hj
      rw [← gradient j hj, ← total_mul]
      apply total_congr
      intro i _
      exact Int.mul_right_comm _ _ _
    _ = total rows (fun i => total cols (fun j => a i j * r j * p i)) :=
      exchange cols rows (fun j i => a i j * r j * p i)
    _ = total rows (fun _ => 0) := by
      apply total_congr
      intro i hi
      rw [total_mul cols (fun j => a i j * r j), feasible i hi, Int.zero_mul]
    _ = 0 := total_zero rows

abbrev Cell := Edge × Component

def entries (es : List Edge) : List Cell :=
  es.flatMap (fun e => e.row.map (fun v => (e,v)))

def gap (S : Int) (j : Cell) : Int := S * j.2.1 - j.1.x * j.2.2.1

def gradientValue (j : Cell) : Int := j.1.c * j.2.2.1

private theorem row_pairing (S : Int) (e : Edge) (v : Row) :
    total (v.map (fun u => (e,u))) (fun j => gradientValue j * gap S j) =
    e.c * S * dot v - e.c * e.x * yy v := by
  induction v with
  | nil => simp [total, dot, yy]
  | cons u v ih =>
    rcases u with ⟨x,y,i⟩
    rw [List.map_cons, total_cons, ih, dot, yy]
    simp only [gradientValue, gap, Int.mul_sub, Int.mul_add, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm]
    omega

private theorem total_append (xs ys : List α) (f : α → Int) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => rw [List.cons_append, total_cons, ih, total_cons, Int.add_assoc]

theorem work_minus_energy (S : Int) (es : List Edge) :
    total es (work S) - total es energy =
    total (entries es) (fun j => gradientValue j * gap S j) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [total_cons, total_cons, show entries (e::es) =
      (e.row.map (fun u => (e,u))) ++ entries es by rfl, total_append, row_pairing, e.drop]
    unfold work energy at *
    omega

/-- A flattened system of linear constraints. Each column is indexed
by edge and commodity. Sums are over the indicated finite lists. -/
structure Network (S : Int) (es : List Edge) (α : Type) where
  rows : List α
  coeff : α → Nat → Nat → Int
  potential : α → Int
  transpose : ∀ j ∈ entries es,
    total rows (fun i => coeff i j.1.index j.2.2.2 * potential i) = gradientValue j
  sameDemand : ∀ i ∈ rows,
    total (entries es) (fun j => coeff i j.1.index j.2.2.2 * gap S j) = 0

theorem Network.work_eq_energy {es : List Edge} (net : Network S es α) :
    total es (work S) = total es energy := by
  have h := orthogonal net.rows (entries es)
    (fun i j => net.coeff i j.1.index j.2.2.2) net.potential (gap S) gradientValue
    net.transpose net.sameDemand
  rw [← work_minus_energy] at h
  omega

/-- The network derivative estimate needs neither strict positivity
of comparator capacities nor uniqueness of the comparator. -/
theorem network_divergence {es : List Edge} (net : Network S es α) (hS : 0 < S)
    (w : Edge → Int) (hw : ∀ e ∈ es, Supports S e.z (w e)) :
    total es (drift w) + total es (cost S) + total es energy ≤
      2 * total es (aim S) :=
  weighted_divergence hS w es hw net.work_eq_energy

theorem network_endpoints {es : List Edge} (net : Network S es α) (hS : 0 < S)
    (useLinear : Edge → Bool) :
    total es (drift (fun e => if useLinear e then linear S e.z else quadratic S e.z))
      + total es (cost S) + total es energy ≤ 2 * total es (aim S) :=
  endpoint_laws hS es useLinear net.work_eq_energy

/-! ## A fractional power and a sign check -/

/-- A genuine interior exponent, μ = 3/2. Write the physical drop as
(t / d)² with S = d². Then the scaled response satisfies the given
polynomial identity. Both support inequalities follow by factoring. -/
theorem three_halves_support {d t w : Int} (hd : 0 < d) (ht : 0 ≤ t)
    (resp : 3*w = 4 * (d * (t*t*t-d*d*d))) : Supports (d*d) (t*t) w := by
  have h := square (t-d)
  have h₁ := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ d by omega) ht) h
  have h₂ := Int.mul_nonneg (square d) h
  have h₃ := Int.mul_nonneg (square t) h
  have h₄ : 3*w = 4*(d*(t*t*t)) - 4*(d*(d*d*d)) := by
    rw [resp, Int.mul_sub d, Int.mul_sub 4]
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm] at h₁ h₂ h₃
  have he : 3*w = 4*(d*(t*(t*t))) - 4*(d*(d*(d*d))) := by
    simpa only [Int.mul_assoc] using h₄
  unfold Supports linear quadratic
  simp only [Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  constructor <;> omega

/-- The actual flow x·u has norm x·z in physical units. -/
def actualCost (S : Int) (e : Edge) := e.c * e.x * (S * e.z)

/-- The gap is a weighted sum of squares. -/
theorem objective_lower (S : Int) (es : List Edge) :
    2 * total es (actualCost S) ≤ total es (cost S) + total es energy := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    have h := Int.mul_nonneg (Int.mul_nonneg e.hc e.hx) (square (S-e.z))
    simp only [total_cons]
    have he : actualCost S e + actualCost S e ≤ cost S e + energy e := by
      simp only [actualCost, cost, energy, Int.mul_sub, Int.sub_mul, Int.mul_add,
        Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h ⊢
      omega
    omega

/-- An optimal feasible comparator always satisfies the last hypothesis,
since the current flow is feasible. No optimality test is assumed here. -/
theorem comparator_descent {es : List Edge} (net : Network S es α) (hS : 0 < S)
    (w : Edge → Int) (hw : ∀ e ∈ es, Supports S e.z (w e))
    (cheap : total es (aim S) ≤ total es (actualCost S)) :
    total es (drift w) ≤ 0 := by
  have := network_divergence net hS w hw
  have := objective_lower S es
  omega

/-- Any supported response has the correct sign for decreasing Φ.
The product vanishes at a unit drop. -/
theorem support_sign {z w : Int} (hS : 0 < S) (hz : 0 ≤ z) (h : Supports S z w) :
    0 ≤ (z*z - S*S) * w := by
  by_cases hi : S ≤ z
  · have ht : 0 ≤ S*(z-S) := Int.mul_nonneg (by omega) (by omega)
    have h₁ : S*S ≤ z*z := Int.mul_le_mul hi hi (by omega) hz
    apply Int.mul_nonneg (by omega)
    have h₂ := h.1
    unfold linear at h₂
    omega
  · have h₁ := Int.mul_self_lt_mul_self hz (show z < S by omega)
    have h₂ := h.2
    unfold quadratic at h₂
    have h₃ := Int.mul_nonneg (show 0 ≤ -(z*z-S*S) by omega) (show 0 ≤ -w by omega)
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using h₃

/-- This expression is proportional to minus the derivative of Φ
for the flow law, with nonnegative edge speed and exponent factors.
The analytic gradient formula itself is external. -/
theorem objective_descent (hS : 0 < S) (es : List Edge) (w speed : Edge → Int)
    (hw : ∀ e ∈ es, Supports S e.z (w e)) (hv : ∀ e ∈ es, 0 ≤ speed e) :
    0 ≤ total es (fun e => e.c * e.x * speed e * ((e.z*e.z-S*S) * w e)) := by
  induction es with
  | nil => exact Int.le_refl _
  | cons e es ih =>
    rw [total_cons]
    exact Int.add_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg e.hc e.hx) (hv e (by simp)))
        (support_sign hS e.hz (hw e (by simp))))
      (ih (fun i hi => hw i (List.mem_cons_of_mem _ hi))
        (fun i hi => hv i (List.mem_cons_of_mem _ hi)))


/-! ## Rational powers with exact rational data

For exponent p/q, represent z in physical units as (t/d)^q.
The response then uses (t/d)^p. The secant comparison below proves
the whole rational-exponent interval on those data, without calculus.
-/

private theorem increment {d t : Int} (hd : 0 < d) (ht : 0 ≤ t) (n : Nat) :
    d * (t^n - d^n) ≤ (n : Int) * t^n * (t-d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Int.mul_le_mul_of_nonneg_left ih (show 0 ≤ d by omega)
    have g := Int.mul_nonneg
      (Int.mul_nonneg (Int.ofNat_nonneg (n+1)) (Int.pow_nonneg (m:=n) ht)) (square (t-d))
    simp only [Int.natCast_succ, Int.pow_succ, Int.mul_sub, Int.sub_mul, Int.add_mul,
      Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm] at h g ⊢
    omega

private def num (t d : Int) (n : Nat) := t^n - d^n
private def den (d : Int) (n : Nat) := (n : Int) * d^n

private theorem den_pos {d : Int} {n : Nat} (hd : 0 < d) (hn : 0 < n) :
    0 < den d n := Int.mul_pos (by omega) (Int.pow_pos hd)

private theorem ordered_secants {d t : Int} (hd : 0 < d) (ht : 0 ≤ t)
    {n m : Nat} (hn : 0 < n) (hm : n ≤ m) :
    num t d n * den d m ≤ num t d m * den d n := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : n = m+1
    · rw [he]; exact Int.le_refl _
    have h₁ := ih (by omega)
    have h₂ : num t d m * den d (m+1) ≤ num t d (m+1) * den d m := by
      have h := Int.mul_le_mul_of_nonneg_left (increment hd ht m)
        (Int.pow_nonneg (m:=m) (show 0 ≤ d by omega))
      simp only [num, den, Int.natCast_succ, Int.pow_succ, Int.mul_sub, Int.sub_mul,
        Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_assoc, Int.mul_comm,
        Int.mul_left_comm] at h ⊢
      omega
    apply Int.le_of_mul_le_mul_right _ (den_pos (n:=m) hd (by omega))
    have a := Int.mul_le_mul_of_nonneg_right h₁
      (Int.le_of_lt (den_pos (n:=m+1) hd (by omega)))
    have b := Int.mul_le_mul_of_nonneg_right h₂ (Int.le_of_lt (den_pos hd hn))
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at a b ⊢
    exact Int.le_trans a b

private theorem scale_secants {d t K u v : Int} (hd : 0 < d) (ht : 0 ≤ t)
    {n m : Nat} (hn : 0 < n) (hm : n ≤ m) (hK : 0 ≤ K)
    (hu : den d n * u = K * num t d n) (hv : den d m * v = K * num t d m) :
    u ≤ v := by
  apply Int.le_of_mul_le_mul_left _ (den_pos hd hn)
  apply Int.le_of_mul_le_mul_left _ (den_pos (n:=m) hd (by omega))
  rw [hu, Int.mul_left_comm (den d m) (den d n), hv]
  have h := Int.mul_le_mul_of_nonneg_left (ordered_secants hd ht hn hm) hK
  simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h

private theorem pow_double (a : Int) (n : Nat) : a^(n+n) = a^n * a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+(n+1) = n+n+1+1 by omega, Int.pow_succ, Int.pow_succ, ih, Int.pow_succ]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- For any rational exponent p/q in [1,2], the two scalar support
bounds hold whenever the drop and power are represented by a common
rational q-th root and the response is representable at scale 2 S². -/
theorem rational_power_support {z w d t : Int} {p q : Nat} (hd : 0 < d) (ht : 0 ≤ t)
    (hq : 0 < q) (hp : q ≤ p) (hp' : p ≤ q+q)
    (root : d^q * z = S * t^q)
    (resp : (p : Int) * d^p * w = ((q : Int)+q)*S*S*(t^p-d^p)) :
    Supports S z w := by
  let K := ((q : Int)+q)*S*S
  have hK : 0 ≤ K := by
    unfold K
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (by omega) (square S)
  have hw : den d p * w = K * num t d p := resp
  constructor
  · apply scale_secants hd ht hq hp hK _ hw
    have hx := congrArg (fun a => (q : Int)*S*a) root
    simp only [den, num, K, linear, Int.mul_sub, Int.sub_mul, Int.add_mul,
      Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at hx ⊢
    omega
  · apply scale_secants hd ht (show 0 < p by omega) hp' hK hw
    have hx := congrArg (fun a => (q : Int)*a*a) root
    simp only [den, num, K, quadratic, pow_double, Int.natCast_add, Int.mul_sub, Int.sub_mul,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at hx ⊢
    omega

/-- Rational exponents can differ between edges, as can witnesses
for the exact rational roots. A single S scales all network data. -/
theorem network_powers {es : List Edge} (net : Network S es α) (hS : 0 < S)
    (w : Edge → Int)
    (law : ∀ e ∈ es, ∃ (d t : Int) (p q : Nat), 0 < d ∧ 0 ≤ t ∧ 0 < q ∧
      q ≤ p ∧ p ≤ q+q ∧ d^q * e.z = S * t^q ∧
      (p : Int) * d^p * w e = ((q : Int)+q)*S*S*(t^p-d^p)) :
    total es (drift w) + total es (cost S) + total es energy ≤
      2 * total es (aim S) := by
  apply network_divergence net hS
  intro e he
  obtain ⟨d,t,p,q,hd,ht,hq,hp,hp',root,resp⟩ := law e he
  exact rational_power_support hd ht hq hp hp' root resp

end Physarum
