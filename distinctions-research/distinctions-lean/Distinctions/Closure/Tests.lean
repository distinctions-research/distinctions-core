module

public import Distinctions.Closure.Ordered

@[expose] public section

namespace Distinctions.Closure
theorem ledger (a b c d A B C D H : ℝ)
    (h0 : a=A) (h1 : b=B) (h2 : c=C) (h3 : d=H) :
    H-D = (d-c-b+a)-(D-C-B+A) := by
  linear_combination -h0 + h1 + h2 - h3

theorem boundedLedger (a b c d A B C D H g f h e0 e1 e2 e3 : ℝ)
    (q0 : a-A ≤ e0) (q1 : B-b ≤ e1) (q2 : C-c ≤ e2) (q3 : d-H ≤ e3)
    (u : D-C-B+A ≤ f) (v : -(d-c-b+a) ≤ h)
    (w : g ≤ D-H) : g ≤ f+h+e0+e1+e2+e3 := by
  linarith

theorem collectorShell (E p d l m : ℝ) (h : E^2 = m^2+p^2)
    (gain : d*E = l*p^2) :
    (E+d/2)^2 - (d/2)^2 - p^2*(1+l) = m^2 := by
  linear_combination h + gain

theorem receiver (m d : ℝ) :
    (m+d)^2 - d^2 = m^2+2*m*d := by ring

theorem relay (B d : ℝ) (f : ℕ → ℝ)
    (h0 : f 0 = B) (step : ∀ n, f (n+1) = f n + d) :
    ∀ n : ℕ, f n = B + (n : ℝ)*d := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [step,ih,Nat.cast_succ];ring

theorem triangleCosts (n s c : ℝ)
    (a b : ℝ) (h1 : a=3*c*n+s*n^2) (h2 : b=3*c*n-s*n^2) :
    a-b=2*s*n^2 ∧ a+b=6*c*n := by
  constructor <;> linarith

end Distinctions.Closure
