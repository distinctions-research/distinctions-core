module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/- Exact compression of conserved outputs through a pair of records.
   W and V can be a coisometry and its adjoint, without that restriction. -/
namespace Distinctions.Observer.Weight
section
variable {R : Type} [CommRing R] {I O : Type} [Fintype I] [Fintype O]

theorem compressed_term (P : Matrix I I R) (V : Matrix O I R)
    (W : Matrix I O R) (X F : Matrix O O R)
    (out : F * V = V * P) (back : W * F = P * W) (miss : F * X = X * F) :
    P * (W * X * V) = (W * X * V) * P := by
  calc
    _ = P * W * X * V := by simp only [Matrix.mul_assoc]
    _ = W * (F * X) * V := by rw [← back, Matrix.mul_assoc W F X]
    _ = W * (X * F) * V := by rw [miss]
    _ = W * X * V * P := by simp only [Matrix.mul_assoc, out]

theorem two_records (P G : Matrix I I R) (V : Matrix O I R)
    (W : Matrix I O R) (A B F T : Matrix O O R)
    (read1 : F * V = V * P) (read2 : T * V = V * P)
    (back1 : W * F = P * W) (back2 : W * T = P * W)
    (miss1 : F * A = A * F) (miss2 : T * B = B * T)
    (balance : G = W * (A + B) * V) :
    P * G = G * P := by
  rw [balance, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    compressed_term P V W A F read1 back1 miss1,
    compressed_term P V W B T read2 back2 miss2]

theorem hidden_balance (P G H : Matrix I I R)
    (h : G * H = H * G) (w : P = G - H) :
    P * H = H * P := by rw [w,Matrix.sub_mul,Matrix.mul_sub,h]
end

theorem transition (g h z r : ℝ) (h1 : g = h+z) (h2 : 0 ≤ z-r) :
    r + h ≤ g := by linarith

theorem negative_branch (s b L a : ℝ) (hl : 0 ≤ L) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hg : L+(L+1)*a+L*b ≤ s) :
    L ≤ s-a := by nlinarith

theorem positive_branch (s b L a : ℝ) (hl : 1 ≤ L) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hg : L+2+(L-1)*a+L*b ≤ s) :
    L+2 ≤ s := by nlinarith

theorem two_prices (g h a b c : ℝ)
    (p : 0 ≤ g-a+c) (q : 0 ≤ h-b-c) :
    a+b ≤ g+h := by linarith

theorem mismatch_sum (a b c r : ℝ) (h : c = b - a) (e : c ≤ r) (ea : a ≤ r) :
    b ≤ 2*r := by linarith

theorem charge_size (value alpha b a x : ℝ)
    (eq : value = 3*alpha*a - b*a^2-x) :
    9*alpha^2 - 4*b*value = (2*b*a-3*alpha)^2 + 4*b*x := by
  rw [eq]; ring

theorem resource_ceiling (value alpha b a x : ℝ)
    (eq : value = 3*alpha*a - b*a^2-x) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    4*b*value ≤ 9*alpha^2 := by
  nlinarith [charge_size value alpha b a x eq, sq_nonneg (2*b*a-3*alpha)]

theorem recoil (a b r u v : ℝ) (e : r = a-b) (p : a*u = b*v) :
    a*(v-u) = r*v := by rw [e]; nlinarith

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped RealInnerProductSpace

/-- Mean calibration on two cuts, at the level of orthogonal projections. -/
theorem two_pinches (A B : E → E) (x y : E)
    (a : ∀ u v, ⟪u, A v⟫ = ⟪A u, v⟫)
    (b : ∀ u v, ⟪u, B v⟫ = ⟪B u, v⟫)
    (ax : A x = x) (by' : B y = y)
    (eqx : A y = x) (eqy : B x = y) : x = y := by
  have h : ⟪x - y, x - y⟫ = 0 := by
    have h1 := a x y
    have h2 := b y x
    rw [ax,eqx] at h1
    rw [by',eqy] at h2
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)
end

section
variable {R : Type} [CommRing R] {I J N : Type}
    [Fintype I] [Fintype J] [Fintype N] [DecidableEq N]

/-- Sharp-label conservation for a full family of transitions. -/
theorem single_switch (A B : Matrix N N R) (P : I → Matrix N N R)
    (Q : J → Matrix N N R) (p : ∑ i, P i = 1) (q : ∑ j, Q j = 1)
    (h : ∀ i j, B * (Q j * P i) = (Q j * P i) * A) : B = A := by
  have r : ∑ i, ∑ j, Q j * P i = 1 := by
    simp_rw [← Matrix.sum_mul, q, Matrix.one_mul]
    exact p
  calc
    B = B * (∑ i, ∑ j, Q j * P i) := by rw [r, Matrix.mul_one]
    _ = (∑ i, ∑ j, Q j * P i) * A := by simp_rw [Matrix.mul_sum, h, Matrix.sum_mul]
    _ = A := by rw [r, Matrix.one_mul]
end
end Distinctions.Observer.Weight
