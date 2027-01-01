module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Distinctions.Collision

def evalRow : List ℤ → List ℝ → ℝ
  | r::rs, x::xs => (r:ℝ)*x + evalRow rs xs
  | _, _ => 0

def plusRow (a : ℤ) : List ℤ → List ℤ → List ℤ
  | [], w => w
  | r::rs, [] => (a*r)::plusRow a rs []
  | r::rs, w::ws => (a*r+w)::plusRow a rs ws

def combine : List ℤ → List (List ℤ) → List ℤ
  | a::as, r::rs => plusRow a r (combine as rs)
  | _, _ => []

theorem plusEval (a : ℤ) (r s : List ℤ) (x : List ℝ) :
    evalRow (plusRow a r s) x = (a:ℝ)*evalRow r x + evalRow s x := by
  induction r generalizing s x with
  | nil => simp [plusRow,evalRow]
  | cons h t ih =>
    cases s <;> cases x <;> simp [plusRow,evalRow,ih] <;> ring

theorem sound (coeff : List ℤ) (rows : List (List ℤ)) (x : List ℝ)
    (h : ∀ r ∈ rows, evalRow r x = 0) : evalRow (combine coeff rows) x = 0 := by
  induction coeff generalizing rows with
  | nil => simp [combine,evalRow]
  | cons a as ih =>
    cases rows with
    | nil => simp [combine,evalRow]
    | cons r rs =>
      rw [combine, plusEval, h r (by simp), ih rs (by intro m hm; exact h m (by simp [hm]))]
      ring

theorem useCertificate (A B R : List (List ℤ))
    (cert : B.map (fun v => combine v A) = R) (x : List ℝ)
    (h : ∀ r ∈ A, evalRow r x = 0) : ∀ r ∈ R, evalRow r x = 0 := by
  rw [← cert]
  intro r hr
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
  exact sound v A x h

theorem field (s r g t u k l : ℝ)
    (law : s - r*g/4 = k*(t-u*g/4)) (traceEq : r+k*u=4*l) :
    s - r*g/2 + l*g = k*t := by
  linear_combination law - (g/4)*traceEq

theorem common (A B X Y x y : ℝ) (h : A*Y - B*X ≠ 0)
    (p : x*A=y*X) (q : x*B=y*Y) : x=0 ∧ y=0 := by
  have hx : (A*Y-B*X)*x=0 := by linear_combination Y*p-X*q
  have hy : (A*Y-B*X)*y=0 := by linear_combination B*p-A*q
  exact ⟨(mul_eq_zero.mp hx).resolve_left h,(mul_eq_zero.mp hy).resolve_left h⟩

theorem thirdFlux (p m : ℝ) (h : 0 < m) :
    2*(2*p^3/(m^2+p^2) - (2*p)^3/(m^2+4*p^2)) =
      -12*m^2*p^3 / ((m^2+p^2)*(m^2+4*p^2)) := by
  have h1 : m^2+p^2≠0 := by nlinarith [sq_pos_of_pos h,sq_nonneg p]
  have h2 : m^2+4*p^2≠0 := by nlinarith [sq_pos_of_pos h,sq_nonneg p]
  field_simp
  ring

end Distinctions.Collision
