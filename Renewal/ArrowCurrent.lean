module

public import Std

@[expose] public section
/- Finite exact steps only. The tree representation, operator and entropy proofs
   require the analysis in the paper. The integer energy below is for a real
   component of one parity subsequence after scaling to an integer grid. -/
namespace RecordArrow

def valid : List Nat → Prop
| [] => True
| [_] => True
| a::b::xs => a ≠ b ∧ valid (b::xs)

def edit (a : Nat) : List Nat → List Nat
| [] => [a]
| b::xs => if b = a then xs else a::b::xs

theorem self_inverse (a : Nat) (xs : List Nat) (ok : valid xs) :
    edit a (edit a xs) = xs := by
  cases xs with
  | nil => simp [edit]
  | cons b ys =>
    by_cases e : b = a
    · subst b
      cases ys with
      | nil => simp [edit]
      | cons c zs =>
        have h : c ≠ a := Ne.symm (show a ≠ c from ok.1)
        simp [edit, h]
    · simp [edit, e]

theorem branch_boundary (b : Int) (hb : 2 ≤ b) : b ≤ 2*(b-1) := by omega

def gaps (prev : Int) : List Int → Int
| [] => 2*(prev*prev)
| x::xs => 2*((prev-x)*(prev-x)) + gaps x xs

def expanded (p : Int) : List Int → Int
| [] => 2*(p*p)
| x::xs => 2*(p*p)-4*(p*x)+2*(x*x)+expanded x xs

theorem identity (p : Int) (xs : List Int) : expanded p xs = gaps p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [expanded, gaps, ih]
    have h : (p-x)*(p-x) = p*p-p*x-p*x+x*x := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm x p]
      omega
    omega

theorem sq_nonneg (p : Int) : 0 ≤ p*p := by
  by_cases h : 0 ≤ p
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -p := by omega
    have hr := Int.mul_nonneg h' h'
    rw [Int.neg_mul,Int.mul_neg,Int.neg_neg] at hr
    exact hr

theorem sq_zero (p : Int) (h : p*p = 0) : p = 0 := by
  rcases Int.mul_eq_zero.mp h with e | e <;> exact e

theorem vanishing (p : Int) (xs : List Int) :
    0 ≤ gaps p xs ∧ (gaps p xs = 0 → p = 0 ∧ ∀ x ∈ xs, x = 0) := by
  induction xs generalizing p with
  | nil =>
    rw [gaps]
    have h := sq_nonneg p
    exact ⟨by omega,fun z => ⟨sq_zero p (by omega),by simp⟩⟩
  | cons x ys ih =>
    rcases ih x with ⟨h,q⟩
    rw [gaps]
    have hn := sq_nonneg (p-x)
    refine ⟨by omega,?_⟩
    intro eq
    have hz := q (by omega)
    have he := sq_zero (p-x) (by omega)
    refine ⟨by omega, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with e | e
    · exact e.trans hz.1
    · exact hz.2 u e

theorem positive_current (p : Int) (xs : List Int)
    (nz : p ≠ 0 ∨ ∃ y ∈ xs, y ≠ 0) : 0 < expanded p xs := by
  rw [identity]
  rcases vanishing p xs with ⟨h,q⟩
  by_cases e : gaps p xs = 0
  · rcases q e with ⟨hp,hx⟩
    rcases nz with u | ⟨y,hy,hne⟩
    · exact False.elim (u hp)
    · exact False.elim (hne (hx y hy))
  · omega

end RecordArrow
