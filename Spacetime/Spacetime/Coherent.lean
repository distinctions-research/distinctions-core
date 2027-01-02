module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# An order-three coherent refusal

A basis state records whether the signs cancel, then the sign of the
first receipt. Thus exchanging the ports flips the sign exactly in
the cancellation sector. Reversing both signs always flips it.

The four-dimensional gate preserves this question but may act coherently
inside its two sectors. No spatial geometry or dynamics of repeated offers
is used.
-/

@[expose] public section
noncomputable section
namespace Coherent
open Matrix Complex
abbrev Pair := Bool × Bool
abbrev Gate := Matrix Pair Pair ℂ
abbrev Block := Matrix Bool Bool ℂ

def swap (x : Pair) : Pair := (x.1, if x.1 then !x.2 else x.2)
def flip (x : Pair) : Pair := (x.1, !x.2)

structure Law (F : Gate) : Prop where
  unitary : Fᴴ * F = 1
  cubic : F ^ 3 = 1
  preserve : ∀ x y : Pair, x.1 ≠ y.1 → F x y = 0
  ports : ∀ x y, F (swap x) (swap y) = F x y
  reverse : ∀ x y, F (flip x) (flip y) = Fᴴ x y

def block (F : Gate) (c : Bool) : Block := of fun i j => F (c,i) (c,j)
def lift (A : Block) : Gate := of fun x y =>
  if x.1 = y.1 then (if x.1 then (1 : Block) else A) x.2 y.2 else 0

variable {F : Gate}

theorem square (h : Law F) : F * F = Fᴴ := by
  rw [← pow_two, ← one_mul (F^2), ← h.unitary, mul_assoc, ← pow_succ', h.cubic, mul_one]

theorem slice (h : Law F) (c : Bool) :
    block F c * block F c = (block F c)ᴴ ∧ (block F c)ᴴ * block F c = 1 := by
  constructor
  · ext i j
    have e := congrFun (congrFun (square h) (c,i)) (c,j)
    cases c <;> simpa [block, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      h.preserve (false,i) (true,false) (by simp),
      h.preserve (false,i) (true,true) (by simp),
      h.preserve (true,i) (false,false) (by simp),
      h.preserve (true,i) (false,true) (by simp)] using e
  · ext i j
    have e := congrFun (congrFun h.unitary (c,i)) (c,j)
    cases c <;> simpa [block, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.one_apply,
      h.preserve (false,false) (true,j) (by simp),
      h.preserve (false,true) (true,j) (by simp),
      h.preserve (true,false) (false,j) (by simp),
      h.preserve (true,true) (false,j) (by simp)] using e

theorem inert (h : Law F) : block F true = 1 := by
  have eq : (block F true)ᴴ = block F true := by
    ext i j
    exact (h.reverse (true,i) (true,j)).symm.trans (h.ports _ _)
  obtain ⟨s,u⟩ := slice h true
  rw [eq] at u
  exact eq.symm.trans (s.symm.trans u)

theorem assemble (h : Law F) : F = lift (block F false) := by
  ext ⟨c,i⟩ ⟨d,j⟩
  by_cases a : c = d
  · subst d
    cases c
    · rfl
    · exact congrFun (congrFun (inert h) i) j
  · simpa [lift,a] using h.preserve (c,i) (d,j) a

def polar (x y u v : ℝ) : Block := of fun i j =>
  if i then (if j then ↑x - ↑y * I else ↑v) else
    (if j then ↑u else ↑x + ↑y * I)

theorem coordinates (h : Law F) :
    ∃ x y u v : ℝ, block F false = polar x y u v := by
  let A := block F false
  have rev (i j : Bool) : A (!i) (!j) = star (A j i) := h.reverse (false,i) (false,j)
  refine ⟨(A false false).re, (A false false).im, (A false true).re, (A true false).re, ?_⟩
  change A = _
  ext i j
  cases i <;> cases j
  · simp [polar]
  · exact (Complex.conj_eq_iff_re.mp (rev true false).symm).symm
  · exact (Complex.conj_eq_iff_re.mp (rev false true).symm).symm
  · rw [show A true true = star (A false false) from rev false false]
    simp [polar, sub_eq_add_neg, Complex.ext_iff]

/-- The equal-sign block of a nontrivial command. -/
def turn (a b : ℝ) : Block :=
  polar (-1/2) (√3/2 * a) (√3/2 * b) (-(√3/2 * b))

theorem reduce {x y u v : ℝ} (h : polar x y u v * polar x y u v = (polar x y u v)ᴴ)
    (n : (polar x y u v)ᴴ * polar x y u v = 1) :
    polar x y u v = 1 ∨ ∃ a b : ℝ, a^2 + b^2 = 1 ∧ polar x y u v = turn a b := by
  have t := congrArg Complex.im (congrFun (congrFun h false) false)
  have s := congrArg Complex.re (congrFun (congrFun h false) true)
  have r := congrArg Complex.re (congrFun (congrFun h true) false)
  have w := congrArg Complex.re (congrFun (congrFun n true) true)
  simp [polar, Matrix.mul_apply] at t s r w
  by_cases d : 2*x + 1 = 0
  · right
    have xx : x = -1/2 := by linarith
    subst x
    have vv : v = -u := by linarith
    subst vv
    have sq : (√3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
    have pos : (0 : ℝ) < √3 := by positivity
    refine ⟨2*y/√3, 2*u/√3, ?_, ?_⟩
    · field_simp
      linarith
    · unfold turn
      rw [show √3/2 * (2*y/√3) = y by field_simp,
        show √3/2 * (2*u/√3) = u by field_simp]
  · left
    have yy : y = 0 := (mul_eq_zero.mp (show (2*x+1)*y=0 by linarith)).resolve_left d
    have uv : u = v := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (2*x+1)*(u-v)=0 by linarith)).resolve_left d)
    subst y
    subst uv
    have sym : (polar x 0 u u)ᴴ = polar x 0 u u := by
      ext i j
      cases i <;> cases j <;> simp [polar]
    rw [sym] at n
    exact sym.symm.trans (h.symm.trans n)

theorem classification (h : Law F) :
    F = 1 ∨ ∃ a b : ℝ, a^2 + b^2 = 1 ∧ F = lift (turn a b) := by
  obtain ⟨x,y,u,v,eq⟩ := coordinates h
  obtain ⟨s,n⟩ := slice h false
  rw [eq] at s n
  rw [assemble h, eq]
  rcases reduce s n with e | ⟨a,b,hc,hf⟩
  · left
    rw [e]
    ext ⟨c,i⟩ ⟨d,j⟩
    cases c <;> cases d <;> simp [lift, Matrix.one_apply]
  · exact Or.inr ⟨a,b,hc,congrArg lift hf⟩

theorem lift_law {A : Block} (s : A * A = Aᴴ) (n : Aᴴ * A = 1)
    (r : ∀ i j : Bool, A (!i) (!j) = star (A j i)) : Law (lift A) := by
  have mul (U V : Block) : lift U * lift V = lift (U * V) := by
    ext ⟨c,i⟩ ⟨d,j⟩
    cases c <;> cases d <;>
      simp [lift, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

  have adj : (lift A)ᴴ = lift Aᴴ := by
    ext ⟨c,i⟩ ⟨d,j⟩
    cases c <;> cases d <;> simp [lift, Matrix.one_apply]; cases i <;> cases j <;> simp
  have e : lift 1 = 1 := by
    ext ⟨c,i⟩ ⟨d,j⟩
    cases c <;> cases d <;> simp [lift, Matrix.one_apply]
  constructor
  · rw [adj, mul, n, e]
  · rw [pow_succ, pow_two, mul, s, mul, n, e]
  · intro x y h
    simp [lift,h]
  · rintro ⟨c,i⟩ ⟨d,j⟩
    cases c <;> cases d <;> simp [lift,swap,Matrix.one_apply]
  · rintro ⟨c,i⟩ ⟨d,j⟩
    cases c <;> cases d <;> simp [lift,flip,Matrix.one_apply,r]; cases i <;> cases j <;> simp

theorem turn_law (a b : ℝ) (h : a^2 + b^2 = 1) : Law (lift (turn a b)) := by
  have sq : (√3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have norm : (√3/2*a)^2 + (√3/2*b)^2 = (3:ℝ)/4 := by
    rw [mul_pow, mul_pow, ← mul_add, h, div_pow, sq]
    norm_num
  apply lift_law
  · ext i j
    cases i <;> cases j <;>
      simp [turn, polar, Matrix.mul_apply, Complex.ext_iff] <;> constructor <;> nlinarith
  · ext i j
    cases i <;> cases j <;>
      simp [turn, polar, Matrix.mul_apply, Complex.ext_iff] <;> constructor <;> nlinarith
  · intro i j
    cases i <;> cases j <;> simp [turn, polar, Complex.ext_iff]

def RealEntries (F : Gate) : Prop := ∀ i j, (F i j).im = 0

theorem real_iff :
    Law F ∧ RealEntries F ∧ F ≠ 1 ↔ F = lift (turn 0 1) ∨ F = lift (turn 0 (-1)) := by
  constructor
  · rintro ⟨h,r,ne⟩
    obtain e | ⟨a,b,n,e⟩ := classification h
    · contradiction
    have k := r (false,false) (false,false)
    rw [e] at k
    simp [lift, turn, polar] at k
    have z : a = 0 := k
    subst a
    have b' : b = 1 ∨ b = -1 :=
      (sq_eq_one_iff.mp (show b^2 = 1 by simpa using n))
    rcases b' with rfl | rfl <;> simp [e]
  · have ok (b : ℝ) (hb : b^2 = 1) :
        Law (lift (turn 0 b)) ∧ RealEntries (lift (turn 0 b)) ∧ lift (turn 0 b) ≠ 1 := by
      refine ⟨turn_law _ _ (by simp [hb]), ?_, ?_⟩
      · rintro ⟨c,i⟩ ⟨d,j⟩
        cases c <;> cases d <;> cases i <;> cases j <;> simp [lift, turn, polar]
      · intro h
        have t := congrArg Complex.re (congrFun (congrFun h (false,false)) (false,false))
        norm_num [lift, turn, polar] at t
    rintro (rfl | rfl) <;> exact ok _ (by norm_num)

/-- Pauli combination a Z + b Y in the ++, -- basis. -/
def axis (a b : ℝ) : Block := of fun i j =>
  if i then (if j then -(a:ℂ) else b*I) else (if j then -(b:ℂ)*I else a)

theorem generator (a b : ℝ) :
    turn a b - (turn a b)ᴴ = (I * (√3:ℝ) : ℂ) • axis a b := by
  ext i j
  cases i <;> cases j <;> simp [turn, polar, axis, Complex.ext_iff] <;>
    ring

theorem axis_square {a b : ℝ} (h : a^2 + b^2 = 1) : axis a b * axis a b = 1 := by
  ext i j
  cases i <;> cases j <;> simp [axis, Matrix.mul_apply, Complex.ext_iff] <;>
    nlinarith


theorem law_iff : Law F ↔ F = 1 ∨ ∃ a b : ℝ, a^2 + b^2 = 1 ∧ F = lift (turn a b) := by
  refine ⟨classification, ?_⟩
  rintro (rfl | ⟨a,b,n,rfl⟩)
  · constructor
    · simp
    · simp
    · intro x y h
      exact Matrix.one_apply_ne (fun e => h (congrArg Prod.fst e))
    · rintro ⟨c,i⟩ ⟨d,j⟩
      cases c <;> cases d <;> simp [swap, Matrix.one_apply]
    · rintro ⟨c,i⟩ ⟨d,j⟩
      simp [flip, Matrix.one_apply, @eq_comm Bool d c, @eq_comm Bool j i]
  · exact turn_law a b n

/-- On either aligned input the only nontrivial real command changes both
    signs with probability 3/4. -/
theorem real_probability (h : Law F) (r : RealEntries F) (ne : F ≠ 1) (i : Bool) :
    Complex.normSq (F (false,!i) (false,i)) = 3/4 := by
  have sq : (√3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  rcases real_iff.mp ⟨h,r,ne⟩ with rfl | rfl <;> cases i <;>
    simp [lift, turn, polar, Complex.normSq_apply] <;> nlinarith

end Coherent
