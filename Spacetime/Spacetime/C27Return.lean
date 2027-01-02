module

public import Std

@[expose] public section

namespace Distinctions.C27.Record
variable {V : Type}

def total : List V → (V → Rat) → Rat
  | [], _ => 0
  | i::is, f => f i + total is f

theorem total_constant (is : List V) (c : Rat) :
    total is (fun _ => c) = (is.length : Rat) * c := by
  induction is with
  | nil => simp [total]
  | cons i is ih => rw [total,ih,List.length_cons]; grind

theorem total_add (is : List V) (f g : V → Rat) :
    total is (fun i => f i + g i) = total is f + total is g := by
  induction is with
  | nil => simp [total]; grind
  | cons i is ih => simp only [total,ih]; grind

theorem total_sub (is : List V) (f g : V → Rat) :
    total is (fun i => f i - g i) = total is f - total is g := by
  induction is with
  | nil => simp [total]; grind
  | cons i is ih => simp only [total,ih]; grind

theorem total_mul (is : List V) (f : V → Rat) (c : Rat) :
    total is (fun i => c * f i) = c * total is f := by
  induction is with
  | nil => simp [total]
  | cons i is ih => simp only [total,ih]; grind

theorem total_mono (is : List V) (f g : V → Rat)
    (h : ∀ i ∈ is, f i ≤ g i) : total is f ≤ total is g := by
  induction is with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [total]
    grind

theorem square_nonneg (x : Rat) : 0 ≤ x^2 := by
  rw [show x^2 = x*x by grind]
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg h h
    grind




-- If row i of a symmetric transition power has entries f, then a
-- return in twice as many steps is exactly the sum of squares.
theorem echo (xs : List V) (A : V → V → Rat) (o : V)
    (hs : ∀ i, A i o = A o i) :
    total xs (fun j => A o j * A j o) = total xs (fun j => (A o j)^2) := by
  have e : ∀ i, A o i * A i o = (A o i)^2 := by
    intro i
    rw [hs]
    grind
  simp only [e]

theorem scatter (xs : List V) (f : V → Rat) (m : Rat)
    (hm : m = (xs.length : Rat)) (h : total xs f = 1) :
    total xs (fun i => (m*f i-1)^2) =
    m^2 * total xs (fun i => (f i)^2) - m := by
  have e : ∀ i, (m*f i-1)^2 = m^2*(f i)^2 + 1 - (2*m)*f i := by
    intro i
    grind
  simp only [e,total_sub,total_add,total_constant,total_mul,h]
  grind

theorem echo_bound (xs : List V) (A : V → V → Rat) (o : V) (m : Rat)
    (hs : ∀ i, A i o = A o i)
    (hm : m = (xs.length : Rat)) (hp : 0 < m)
    (h : total xs (A o) = 1) :
    1 ≤ m * total xs (fun j => A o j * A j o) := by
  rw [echo xs A o hs]
  have h0 := total_mono xs (fun _ => 0) (fun i => (m*A o i-1)^2)
    (fun i _ => square_nonneg _)
  rw [total_constant,scatter xs (A o) m hm h] at h0
  apply Rat.le_of_mul_le_mul_left _ hp
  grind

theorem capacity (ks : List Nat) (m : Rat) (q : Nat → Rat)
    (h : ∀ k ∈ ks, 1 ≤ m*q k) :
    (ks.length : Rat) ≤ m * total ks q := by
  have h0 := total_mono ks (fun _ => 1) (fun k => m*q k) h
  rw [total_constant,total_mul] at h0
  grind

-- u is the return law. Each two-visit term is u_i times a prefix sum.
theorem visit_pairs (ks : List Nat) (u pref : Nat → Rat) (b : Rat)
    (hu : ∀ i ∈ ks, 0 ≤ u i) (hp : ∀ i ∈ ks, pref i ≤ b)
    (ht : total ks u = b) :
    b + 2 * total ks (fun i => u i * pref i) ≤ b+2*b^2 := by
  have h : ∀ i ∈ ks, u i * pref i ≤ b*u i := by
    intro i hi
    have h0 := Rat.mul_le_mul_of_nonneg_left (hp i hi) (hu i hi)
    grind
  have h0 := total_mono ks (fun i => u i * pref i) (fun i => b*u i) h
  rw [total_mul,ht] at h0
  grind

#print axioms echo
#print axioms scatter
#print axioms echo_bound
#print axioms capacity
#print axioms visit_pairs
end Distinctions.C27.Record
