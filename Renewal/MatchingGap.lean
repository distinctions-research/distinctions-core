module

public import RenewalLaw

@[expose] public section

/-!
# What the linear response needs from the exit marks

The real inner product is represented in orthonormal coordinates after
clearing denominators. Take the largest exit rate as time unit. Write
M for the mass, P/M for twice continuation minus one, D/M for the mean
exit rate, and F/M for the exit-weighted response norm squared. The
trace and resolvent identities used to introduce these scalar inputs
are separate from their finite algebraic consequences.

For matching transitions, the additional hypothesis is a dissipative
channel which resolves each directed graph matrix unit. It is stronger
than having a real Hamiltonian made from a coherent sum.
-/

namespace MatchingGap
open Seed

variable {V : Type}

/-- The response (e,o) is split into reversal-even and reversal-odd
coordinates. An even signed exit source can only see e. The inequality
on F follows from the exit equation with nonnegative dissipation. -/
theorem even_source (xs : List V) (A e o : V → Int) (M P D F : Int)
    (score : P = Q xs o - Q xs e)
    (small : Q xs A ≤ D)
    (loss : Q xs o + Q xs e + D - M ≤ F)
    (balance : F ≤ pair xs A e) :
    7*D ≤ 8*(M-P) := by
  have h := linear_sq xs A e 1 4
  have t : sq 1 = 1 := rfl
  have u : sq 4 = 16 := rfl
  rw [t,u] at h
  omega

/-- At constant rate allow both source components. A nearly perfect
score forces a nearly pure odd source, irrespective of internal speed. -/
theorem odd_source (xs : List V) (A R e o : V → Int) (M P : Int)
    (score : P = Q xs o - Q xs e)
    (small : Q xs A + Q xs R ≤ M)
    (balance : Q xs e + Q xs o ≤ pair xs A e + pair xs R o) :
    3*P ≤ Q xs A + 3*Q xs R ∧ 3*P ≤ M + 2*Q xs R := by
  have h := linear_sq xs A e 1 3
  have k := linear_sq xs R o 1 1
  have t : sq 1 = 1 := rfl
  have u : sq 3 = 9 := rfl
  rw [t,u] at h
  rw [t] at k
  omega

theorem target {M P D L : Int}
    (precision : 10^9*(M-P) < 2*154472*M) :
    (7*D ≤ 8*(M-P) → 7*10^9*D < 2471552*M) ∧
    (3*P ≤ M+2*L → 999536584*M < 10^9*L) := by omega

/-- The two-level Hamiltonian rotates the even and odd coordinates
at frequency w. Put z = w², a/b = 1/(1+z). Its continuation contrast
is (z-1) a²/b². -/
theorem coherent_two (z a b : Int) (eq : b = (1+z)*a) :
    b*b - 8*((z-1)*a*a) = sq ((z-3)*a) := by
  rw [eq]
  unfold sq
  renewal_poly

theorem coherent_optimum (z a b : Int) (eq : b = (1+z)*a) (live : a ≠ 0) :
    8*((z-1)*a*a) ≤ b*b ∧ (8*((z-1)*a*a) = b*b ↔ z = 3) := by
  have e := coherent_two z a b eq
  have h := sq_nn ((z-3)*a)
  have k : sq ((z-3)*a) = 0 ↔ z = 3 := by
    constructor
    · intro t
      unfold sq at t
      have u := (Int.mul_eq_zero.mp t).elim id id
      have v := (Int.mul_eq_zero.mp u).resolve_right live
      omega
    · intro q
      rw [q]
      simp [sq]
  omega

/-- A single resolved jump from u to v sends a graph observable to
the u diagonal and subtracts half of the u row and the u column.
We retain the factor two outside the Lindblad generator. -/
def atIndex [DecidableEq V] (u i : V) (z : Int) := if i = u then z else 0

def jump [DecidableEq V] (B : V → V → Int) (u v i j : V) :=
  2*atIndex u i (atIndex u j (B v v)) - atIndex u i (B i j) - atIndex u j (B i j)

theorem skew_diag (B : V → V → Int) (odd : ∀ i j, B i j = -B j i) (i : V) :
    B i i = 0 := by have := odd i i; omega

variable [DecidableEq V]
abbrev Edge (V : Type) := V × V × Int
def incident (edges : List (Edge V)) (i : V) :=
  S edges fun x => atIndex x.1 i x.2.2

def damping (edges : List (Edge V)) (B : V → V → Int) (i j : V) :=
  S edges fun x => x.2.2 * jump B x.1 x.2.1 i j

theorem off_diagonal (edges : List (Edge V)) (B : V → V → Int)
    (odd : ∀ i j, B i j = -B j i) (i j : V) :
    damping edges B i j = -(incident edges i + incident edges j)*B i j := by
  unfold damping incident
  induction edges with
  | nil => simp [S]
  | cons x xs ih =>
    rw [sum_cons, sum_cons, sum_cons, ih]
    unfold jump
    rw [skew_diag B odd]
    by_cases u : i = x.1 <;> by_cases v : j = x.1 <;>
      simp [atIndex, u, v] <;> renewal_poly


theorem cost (edges : List (Edge V)) (B : V → V → Int)
    (odd : ∀ i j, B i j = -B j i) (i j : V) :
    -(B i j * damping edges B i j) = (incident edges i + incident edges j)*sq (B i j) := by
  rw [off_diagonal edges B odd]
  unfold sq
  renewal_poly

theorem odd_gap (edges : List (Edge V)) (B : V → V → Int)
    (odd : ∀ i j, B i j = -B j i) (g : Int)
    (floor : ∀ i, g ≤ incident edges i) (points : List (V × V)) :
    2*g*Q points (fun p => B p.1 p.2) ≤
      S points (fun p => -(B p.1 p.2 * damping edges B p.1 p.2)) := by
  unfold Q
  rw [← sum_mul]
  apply sum_le
  intro p _
  rw [cost edges B odd]
  exact Int.mul_le_mul_of_nonneg_right (by have := floor p.1; have := floor p.2; omega)
    (sq_nn _)

/-- A matching on an even number 2m of slots has 2f free slots.
At each matching there are m-f deletions and (2f)(2f-1)/2 additions.
The least degree m is attained at zero and at two free slots. -/
theorem matching_degree (m f d : Int) (count : 2*d = 2*(m-f) + 2*f*(2*f-1)) :
    m ≤ d ∧ (m = d ↔ f = 0 ∨ f = 1) := by
  have e : 2*(m-f)+2*f*(2*f-1) = 2*m+4*(f*(f-1)) := by renewal_poly
  by_cases a : f = 0
  · rw [a] at count; simp at count; omega
  by_cases b : f = 1
  · rw [b] at count; simp at count; omega
  by_cases c : 1 < f
  · have h := Int.mul_pos (show 0 < f by omega) (show 0 < f-1 by omega)
    omega
  · have h := Int.mul_pos (show 0 < -f by omega) (show 0 < -(f-1) by omega)
    rw [Int.neg_mul_neg] at h
    omega

theorem matching_floor (m rate : Int) (live : 0 ≤ rate)
    (edges : List (Edge V)) (f d : V → Int)
    (count : ∀ i, 2*d i = 2*(m-f i) + 2*f i*(2*f i-1))
    (rates : ∀ i, d i * rate ≤ incident edges i) (B : V → V → Int)
    (odd : ∀ i j, B i j = -B j i) (points : List (V × V)) :
    2*(m*rate)*Q points (fun p => B p.1 p.2) ≤
      S points (fun p => -(B p.1 p.2 * damping edges B p.1 p.2)) := by
  apply odd_gap edges B odd
  intro i
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right
    (matching_degree m (f i) (d i) (count i)).1 live) (rates i)


/-! ### Unresolved motion on a real cyclic subspace

In the vacuum sector take b i j to be the skew form evaluated
on the pair H^i v, H^j v. Sliding one power across the form has
a defect equal to a matrix element of its commutator with H. -/

theorem slide (b : Nat → Nat → Int) (err : Int)
    (step : ∀ i j, b i (j+1) - b (i+1) j ≤ err)
    (i j k : Nat) :
    b i (j+k) - b (i+k) j ≤ k * err := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have u := step i (j+k)
    have v := ih (i+1)
    rw [show i+1+k=i+(k+1) by omega] at v
    rw [Nat.add_succ, Int.natCast_succ, Int.add_mul, Int.one_mul]
    change b i (j+k+1) - b (i+(k+1)) j ≤ _
    omega

theorem power_bound (b : Nat → Nat → Int) (err : Int)
    (odd : ∀ i j, b i j = -b j i)
    (step : ∀ i j, b i (j+1) - b (i+1) j ≤ err)
    (i k : Nat) :
    2*b i (i+k) ≤ k*err := by
  have u := slide b err step i i k
  have v := odd i (i+k)
  omega

theorem cyclic_zero (b : Nat → Nat → Int)
    (odd : ∀ i j, b i j = -b j i)
    (comm : ∀ i j, b i (j+1) = b (i+1) j)
    (i j : Nat) : b i j = 0 := by
  have e (a c : Nat) : b a c = b (a+c) 0 := by
    induction c generalizing a with
    | zero => rfl
    | succ c ih =>
      rw [comm, ih (a+1), show a+1+c=a+(c+1) by omega]
  have h := odd i j
  rw [e i j, e j i, Nat.add_comm j i] at h
  rw [e i j]
  omega

/-- In a real energy basis the imaginary skew part o has zero
diagonal. Each nonzero coefficient therefore sees a Bohr frequency.
Use the squared minimum spacing as g2. The scale s2 is the square
of a constant exit rate. -/
theorem spectral_cost {U : Type} (cells : List U) (o freq : U → Int)
    (g2 : Int) (gap : ∀ x, o x ≠ 0 → g2 ≤ sq (freq x)) :
    g2 * Q cells o ≤ Q cells (fun x => freq x * o x) := by
  unfold Q
  rw [← sum_mul]
  apply sum_le
  intro x _
  rw [product_sq]
  by_cases h : o x = 0
  · simp [h,sq]
  · exact Int.mul_le_mul_of_nonneg_right (gap x h) (sq_nn _)

/-- Constant rate. The response norm identity supplies the bound on
the weighted frequency cost K. The circulation is coherent here. -/
theorem spectral_score (M P Q0 O K s2 g2 : Int)
    (s : 0 ≤ s2) (g : 0 ≤ g2)
    (score : P ≤ O) (part : O ≤ Q0)
    (freq : g2*O ≤ K)
    (exit : s2*Q0 + K ≤ s2*M) :
    (s2+g2)*P ≤ s2*M := by
  have a := Int.mul_le_mul_of_nonneg_left (Int.le_trans score part) s
  have b := Int.mul_le_mul_of_nonneg_left score g
  rw [Int.add_mul]
  omega


/-! ### Sampling every start

All rates are measured per unit pending mass. U and V are the squared
norms of the odd and even signed sources in the inverse exit metric.
R is the pairing of the odd source with the eventual response. T is
total start contrast, meaning D times (twice success minus one). -/
theorem even_start (T E F : Int) (law : T = -(E+F))
    (diss : 0 ≤ E) (rate : 0 ≤ F) : T ≤ 0 := by omega

theorem start_deficit (D U V E F R T : Int)
    (law : T = 2*R-(E+F))
    (budget : U+V ≤ D) (even : 0 ≤ V)
    (diss : 0 ≤ E) (square : 0 ≤ F-2*R+U) :
    D-T = (D-U-V)+V+E+(F-2*R+U) ∧
    T ≤ U ∧ V+E ≤ D-T ∧ U ≤ D := by omega

omit [DecidableEq V] in
theorem inverse_cost (xs : List V) (a b : V → Int) :
    0 ≤ Q xs b - 2*pair xs a b + Q xs a := by
  have h := Q_nn xs (fun i => a i-b i)
  rw [Q_sub] at h
  omega

theorem start_target (D U T : Int)
    (success : 10^9*(D-T) < 2*154472*D)
    (ceiling : T ≤ U) : 999691056*D < 10^9*U := by omega

end MatchingGap
