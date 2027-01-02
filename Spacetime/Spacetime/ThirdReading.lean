module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Last-choice stripping for paths of arbitrary finite length.
The list head is the most recent edge. O says physical records are orthogonal.
The hypothesis `cross` follows when the two alternatives are K and KS up to
phases, with S self-adjoint. The quantum interpretation and the dimension
bound are in the accompanying manuscript. -/
namespace ThirdReading

def count : List Bool → Nat
  | [] => 0
  | false :: w => count w
  | true :: w => count w + 1

variable (O : List Bool → List Bool → Prop)

def test (n : Nat) : Prop :=
  ∀ x y, List.length x = n → List.length y = n →
    count x % 3 ≠ count y % 3 → O x y

theorem strip (undo : ∀ b x y, O (b::x) (b::y) → O x y)
    {n : Nat} (h : test O (n+1)) : test O n := by
  intro x y hx hy hxy
  apply undo false
  exact h _ _ (by simp [hx]) (by simp [hy]) (by simpa [count] using hxy)

theorem split (cross : ∀ x y, O (false::y) (true::x) → O (false::x) (true::y))
    {n : Nat} (h : test O (n+1)) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n) : O (false::x) (true::y) := by
  by_cases c : count x % 3 = (count y+1) % 3
  · apply cross
    apply h _ _ (by simp [hy]) (by simp [hx])
    simp only [count]
    omega
  · exact h _ _ (by simp [hx]) (by simp [hy]) (by simpa [count] using c)

theorem full (symm : ∀ x y, O x y → O y x)
    (undo : ∀ b x y, O (b::x) (b::y) → O x y)
    (keep : ∀ b x y, O x y → O (b::x) (b::y))
    (cross : ∀ x y, O (false::y) (true::x) → O (false::x) (true::y))
    (n : Nat) (h : test O n) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n) (hne : x ≠ y) : O x y := by
  induction n generalizing x y with
  | zero =>
    have a : x = [] := List.eq_nil_of_length_eq_zero hx
    have b : y = [] := List.eq_nil_of_length_eq_zero hy
    exact False.elim (hne (a.trans b.symm))
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons b x =>
      cases y with
      | nil => simp at hy
      | cons c y =>
        simp only [List.length_cons,Nat.succ.injEq] at hx hy
        cases b <;> cases c
        · exact keep _ _ _ (ih (strip O undo h) _ _ hx hy (by intro f; exact hne (by rw [f])))
        · exact split O cross h x y hx hy
        · exact symm _ _ (split O cross h y x hy hx)
        · exact keep _ _ _ (ih (strip O undo h) _ _ hx hy (by intro f; exact hne (by rw [f])))

theorem miss_bound {p d : ℝ}
    (h : p*(1+d) ≤ d) : 1 ≤ (1+d)^2*(1-p)^2 := by
  have hh : 1 ≤ (1+d)*(1-p) := by nlinarith
  nlinarith [sq_nonneg ((1+d)*(1-p)-1)]

theorem overlap_factor {u v : ℝ} (h : u^2+v^2=1) :
    (u^2-v^2)^2 + (2*u*v)^2 = 1 := by
  calc
    _ = (u^2+v^2)^2 := by ring
    _ = 1 := by rw [h]; norm_num

end ThirdReading
#print axioms ThirdReading.strip
#print axioms ThirdReading.split
#print axioms ThirdReading.full
#print axioms ThirdReading.miss_bound
#print axioms ThirdReading.overlap_factor

namespace ThirdReading
variable (O : List Bool → List Bool → Prop)
def flag (n k : Nat) : Prop :=
  ∀ x y, List.length x = n → List.length y = n →
    count x < k → k ≤ count y → O x y

theorem boundary (symm : ∀ x y, O x y → O y x)
    (undo : ∀ b x y, O (b::x) (b::y) → O x y)
    (keep : ∀ b x y, O x y → O (b::x) (b::y))
    (cross : ∀ x y, O (false::y) (true::x) → O (false::x) (true::y))
    (n k : Nat) (h : flag O n k) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n) (hne : x ≠ y)
    (cx : count x = k) (cy : count y = k) : O x y := by
  induction n generalizing k x y with
  | zero =>
    have a : x = [] := List.eq_nil_of_length_eq_zero hx
    have b : y = [] := List.eq_nil_of_length_eq_zero hy
    exact False.elim (hne (a.trans b.symm))
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons b x =>
      cases y with
      | nil => simp at hy
      | cons c y =>
        simp only [List.length_cons,Nat.succ.injEq] at hx hy
        have neq : b = c → x ≠ y := by
          intro e f
          exact hne (by rw [e,f])
        cases b <;> cases c <;> simp only [count] at cx cy
        · apply keep
          apply ih k _ x y hx hy (neq rfl) cx cy
          intro u v hu hv a b
          exact undo false _ _ (h _ _ (by simp [hu]) (by simp [hv])
            (by simpa [count] using a) (by simpa [count] using b))
        · apply cross
          exact h _ _ (by simp [hy]) (by simp [hx])
            (by simp only [count]; omega) (by simp only [count]; omega)
        · apply symm
          apply cross
          exact h _ _ (by simp [hx]) (by simp [hy])
            (by simp only [count]; omega) (by simp only [count]; omega)
        · apply keep
          apply ih (k-1) _ x y hx hy (neq rfl) (by omega) (by omega)
          intro u v hu hv a b
          exact undo true _ _ (h _ _ (by simp [hu]) (by simp [hv])
            (by simp only [count]; omega) (by simp only [count]; omega))

theorem prefix_test (reach : ∀ x y d, O (List.replicate d true ++ x)
    (List.replicate d true ++ y) → O x y)
    (symm : ∀ x y, O x y → O y x)
    (n k : Nat) (hn : n ≤ k)
    (h : ∀ d, d ≤ k → flag O (n+d) k) : test O n := by
  have cnt : ∀ (w : List Bool) (d : Nat), count (List.replicate d true ++ w) = count w + d := by
    intro w d
    induction d with
    | zero => simp
    | succ d ih => simp [List.replicate_succ, count, ih, Nat.add_assoc]
  have le : ∀ w : List Bool, count w ≤ w.length := by
    intro w
    induction w with
    | nil => simp [count]
    | cons b w ih => cases b <;> simp only [count,List.length_cons] <;> omega
  have aux : ∀ x y : List Bool, x.length = n → y.length = n → count x < count y → O x y := by
    intro x y hx hy lt
    have a := le y
    apply reach x y (k-count y)
    apply h (k-count y) (by omega)
    · simp [hx,Nat.add_comm]
    · simp [hy,Nat.add_comm]
    · rw [cnt]; omega
    · rw [cnt]; omega
  intro x y hx hy ne
  by_cases p : count x < count y
  · exact aux x y hx hy p
  · exact symm _ _ (aux y x hy hx (by omega))

end ThirdReading
#print axioms ThirdReading.boundary
#print axioms ThirdReading.prefix_test
