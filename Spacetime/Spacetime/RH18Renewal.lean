module

public import Std

@[expose] public section

/-! Scalar and finite-list steps of ReturnHome XVIII, Renewal §§2 and 9.
The input inequalities for a spectral ensemble come from the physical
state, its reduced support and the trace-distance assumption. No analytic
spectral theorem or unitary controller construction is asserted here. -/
namespace ReturnHome18.Renewal
open Lean.Grind
set_option maxHeartbeats 1200000

section Averaging
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open OrderedRing

/-- One eigenstate in a finite spectral decomposition. The quantities are
its mixture weight, its actual block weight and the ideal probability of
the support test. -/
structure Atom (K : Type) where
  w : K
  p : K
  q : K

def weight : List (Atom K) → K
  | [] => 0
  | x :: xs => x.w + weight xs

def observed : List (Atom K) → K
  | [] => 0
  | x :: xs => x.w*x.p + observed xs

theorem below (xs : List (Atom K)) (b : K)
    (low : ∀ x ∈ xs, 0 < x.w ∧ x.p < b) :
    observed xs ≤ weight xs*b ∧ (xs ≠ [] → observed xs < weight xs*b) := by
  induction xs with
  | nil => simp only [weight, observed]; grind
  | cons x xs ih =>
    have l := low x (by simp)
    have r := (ih (fun y hy => low y (List.mem_cons_of_mem x hy))).1
    have u := mul_pos l.1 (show 0 < b-x.p by grind)
    rw [observed,weight]
    grind

theorem large_atom (xs : List (Atom K)) (b : K)
    (pos : ∀ x ∈ xs, 0 < x.w)
    (norm : weight xs=1) (mean : b ≤ observed xs) :
    ∃ x ∈ xs, b ≤ x.p := by
  apply Classical.byContradiction
  intro h
  have low : ∀ x ∈ xs, 0 < x.w ∧ x.p < b := by
    intro x hx
    exact ⟨pos x hx, by grind⟩
  have ne : xs ≠ [] := by
    intro z
    rw [z,weight] at norm
    grind
  have t := (below xs b low).2 ne
  rw [norm] at t
  grind

/-- If the largest block of dimension r has weight at least 1-e, and
its controller support test has error at most e and ideal probability
q ≤ p*a/r, the unobserved system must have at least this many levels.
The conclusion is stated after clearing denominators. -/
theorem support_cost (r a p q e : K)
    (hr : 0 ≤ r) (he : 0 ≤ e) (small : 2*e < 1)
    (mass : 1-e ≤ p) (test : p ≤ q+e) (rank : q*r ≤ p*a) :
    (1-2*e)*r ≤ (1-e)*a := by
  by_cases enough : r ≤ a
  · have u := mul_nonneg (show 0 ≤ 1-e by grind) (show 0 ≤ a-r by grind)
    have v := mul_nonneg he hr
    grind
  · have u := mul_nonneg (show 0 ≤ p-(1-e) by grind) (show 0 ≤ r-a by grind)
    have v := mul_nonneg (show 0 ≤ q+e-p by grind) hr
    grind

theorem autonomous_cost (xs : List (Atom K)) (r a e : K)
    (hr : 0 ≤ r) (he : 0 ≤ e) (small : 2*e < 1)
    (norm : weight xs=1) (mean : 1-e ≤ observed xs)
    (ok : ∀ x ∈ xs, 0 < x.w ∧ x.p ≤ x.q+e ∧ x.q*r ≤ x.p*a) :
    (1-2*e)*r ≤ (1-e)*a := by
  obtain ⟨x,hx,h⟩ := large_atom xs (1-e) (fun y hy => (ok y hy).1) norm mean
  have t := ok x hx
  exact support_cost r a x.p x.q e hr he small h t.2.1 t.2.2

theorem exact_cost (xs : List (Atom K)) (r a : K)
    (hr : 0 ≤ r) (norm : weight xs=1) (mean : 1 ≤ observed xs)
    (ok : ∀ x ∈ xs, 0 < x.w ∧ x.p ≤ x.q ∧ x.q*r ≤ x.p*a) :
    r ≤ a := by
  have h := autonomous_cost xs r a 0 hr (by grind) (by grind) norm (by grind)
    (by intro x hx; have := ok x hx; grind)
  grind

/-- Positivity of matching defects. Each deficit is a squared norm of
an orthogonal component. A zero total forces every component to vanish. -/
def total : List K → K
  | [] => 0
  | x :: xs => x+total xs

theorem vanish (xs : List K) (pos : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ total xs ∧ (total xs=0 → ∀ x ∈ xs, x=0) := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih =>
    have u := pos x (by simp)
    have v := ih (fun y hy => pos y (List.mem_cons_of_mem x hy))
    rw [total]
    grind

end Averaging

section Overlap
variable {K I : Type} [Field K]

/-- A path of nonzero Gram overlaps. -/
inductive Path (g : I → I → K) (i : I) : I → Prop where
  | here : Path g i i
  | step {j k : I} : Path g i j → g j k ≠ 0 → Path g i k

/-- For any fixed matrix element of the work, the two sided eigenvector
equations imply equality across the entire connected family. -/
theorem same_block (g : I → I → K) (c : I → K)
    (rule : ∀ i j, g i j*c i=g i j*c j)
    (i j : I) (p : Path g i j) : c i=c j := by
  induction p with
  | here => rfl
  | @step j k _ nonzero ih =>
    have := rule j k
    grind
end Overlap

section Counting
structure Block where
  dim : Nat
  mult : Nat

def size : List Block → Nat
  | [] => 0
  | v :: vs => v.dim*v.mult + size vs

def commuting : List Block → Nat
  | [] => 0
  | v :: vs => v.mult*v.mult + commuting vs

/-- Sum of dimensions bounded in terms of the commutant dimension. -/
theorem ceiling (vs : List Block) (d : Nat)
    (bound : ∀ v ∈ vs, v.dim ≤ d) : size vs ≤ d*commuting vs := by
  induction vs with
  | nil => simp [size,commuting]
  | cons v vs ih =>
    have u := Nat.mul_le_mul_right v.mult (bound v (by simp))
    have t : v.mult ≤ v.mult*v.mult := by
      cases v.mult with
      | zero => omega
      | succ n => exact Nat.le_mul_of_pos_left _ (by omega)
    have w := Nat.mul_le_mul_left d t
    have l := ih (fun x hx => bound x (List.mem_cons_of_mem v hx))
    rw [size,commuting,Nat.mul_add,← Nat.mul_assoc]
    exact Nat.add_le_add (Nat.le_trans u (by rw [Nat.mul_assoc]; exact w)) l

theorem two_banks (vs : List Block) (d b a D L : Nat)
    (bound : ∀ v ∈ vs, v.dim ≤ d)
    (occupancy : size vs = 4^L)
    (counts : commuting vs ≤ 2*b^2)
    (exactController : D*d ≤ a) :
    D*4^L ≤ a*(2*b^2) := by
  have h := ceiling vs d bound
  rw [occupancy] at h
  have k := Nat.mul_le_mul_left D h
  rw [← Nat.mul_assoc] at k
  exact Nat.le_trans k (Nat.mul_le_mul exactController counts)

end Counting

#print axioms below
#print axioms large_atom
#print axioms support_cost
#print axioms autonomous_cost
#print axioms exact_cost
#print axioms vanish
#print axioms same_block
#print axioms ceiling
#print axioms two_banks

end ReturnHome18.Renewal
