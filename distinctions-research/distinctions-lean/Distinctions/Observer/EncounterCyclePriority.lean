module

public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Giving completely failed inputs priority

Here a successful route must also deliver a named singlet on the
other mass after an admitted complete failure. Count the two types
of accepted six-cycles before assigning labels. At most two candidate
values of the number of five-ready cycles need inspection, regardless
of multiplicity. The magnetic state is carried separately.
-/

namespace Distinctions.Observer.EncounterCycle.Priority

/-- r labels are ready, t are unready. Among the unready ones,
f labels represent failure of all pairs on the body. -/
def required (r f : ℕ) := min f (r/5)

/-- A sparse cycle uses one ready label. A dense cycle uses five.
Sparse cycles use only failures outside the designated set. -/
def Legal (r t f a b : ℕ) : Prop :=
  a+5*b ≤ r ∧ 5*a+b ≤ t ∧ 5*a ≤ t-f ∧ required r f ≤ b

def sparseAt (r t f b : ℕ) := min (r-5*b) (min ((t-b)/5) ((t-f)/5))
def score (r t f b : ℕ) := sparseAt r t f b + b

def cap (r t : ℕ) := min t (r/5)
def clip (r t f x : ℕ) := max (required r f) (min x (cap r t))
def pivot (r t : ℕ) := (5*r-t)/24

def chosen (r t f : ℕ) :=
  let u := clip r t f (pivot r t)
  let v := clip r t f (pivot r t+1)
  if score r t f u < score r t f v then v else u

variable {r t f a b : ℕ}

theorem admitted (h : Legal r t f a b) : min b f = required r f := by
  unfold Legal required at *
  omega

theorem seats (hf : f ≤ t) (h : Legal r t f a b) :
    min b f ≤ f ∧ 5*a + (b - min b f) ≤ t-f := by
  unfold Legal at h
  omega

theorem clipped (hf : f ≤ t) (x : ℕ) :
    Legal r t f (sparseAt r t f (clip r t f x)) (clip r t f x) := by
  have he : required r f ≤ clip r t f x ∧ clip r t f x ≤ cap r t := by
    unfold clip required cap
    omega
  unfold Legal sparseAt
  unfold cap at he
  omega

theorem chosen_legal (hf : f ≤ t) :
    Legal r t f (sparseAt r t f (chosen r t f)) (chosen r t f) := by
  simp only [chosen]
  split <;> apply clipped hf

theorem below {d : ℕ} (h : Legal r t f a b) (hbd : b ≤ d) (hcap : d ≤ t)
    (hd : 24*d+t ≤ 5*r) : a+b ≤ score r t f d := by
  unfold score sparseAt
  unfold Legal at h
  omega

theorem above {d : ℕ} (h : Legal r t f a b)
    (hlo : required r f ≤ d) (hdb : d ≤ b) (hd : 5*r ≤ 24*d+t) :
    a+b ≤ score r t f d := by
  by_cases he : d=b
  · subst d
    unfold Legal at h
    unfold score sparseAt
    omega
  have hfd : f ≤ d := by unfold required at hlo; unfold Legal at h; omega
  unfold score sparseAt
  unfold Legal at h
  omega

theorem optimal (h : Legal r t f a b) :
    a+b ≤ score r t f (chosen r t f) := by
  let u := clip r t f (pivot r t)
  let v := clip r t f (pivot r t+1)
  have hb : required r f ≤ b ∧ b ≤ cap r t := by
    unfold Legal at h
    unfold cap
    omega
  have either : a+b ≤ score r t f u ∨ a+b ≤ score r t f v := by
    by_cases hc : 24*b+t ≤ 5*r
    · left
      have hu : b ≤ u ∧ u ≤ t ∧ 24*u+t ≤ 5*r := by
        unfold u clip pivot
        unfold cap at *
        omega
      exact below h hu.1 hu.2.1 hu.2.2
    · by_cases ht : 5*r ≤ t
      · left
        have hu : required r f ≤ u ∧ u ≤ b := by unfold u clip pivot; omega
        exact above h hu.1 hu.2 (by omega)
      · right
        have hv : required r f ≤ v ∧ v ≤ b ∧ 5*r ≤ 24*v+t := by
          unfold v clip pivot
          omega
        exact above h hv.1 hv.2.1 hv.2.2
  change a+b ≤ score r t f (if score r t f u < score r t f v then v else u)
  split <;> omega

end Distinctions.Observer.EncounterCycle.Priority
