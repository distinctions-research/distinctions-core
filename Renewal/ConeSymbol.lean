module

public import ConeAlgebra

@[expose] public section

/-!
# The honeycomb symbol at a valley

C stores z = re + i√3 im. All common denominators have been cleared.
A two-coordinate momentum (x,y) means the Euclidean vector (x,√3 y).
The linear term has a common phase i which can be removed by a
sublattice basis change.
-/
namespace Cone

structure C where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def zero : C := ⟨0,0⟩
def sum (u v : C) : C := ⟨u.re+v.re,u.im+v.im⟩
def times (u v : C) : C := ⟨u.re*v.re-3*(u.im*v.im),u.re*v.im+u.im*v.re⟩
def scale (n : Int) (v : C) : C := ⟨n*v.re,n*v.im⟩
def bar (v : C) : C := ⟨v.re,-v.im⟩
def norm (v : C) := v.re*v.re+3*(v.im*v.im)

theorem bar_bar (u : C) : bar (bar u) = u := by simp [bar]
theorem bar_norm (u : C) : norm (bar u) = norm u := by simp [norm,bar,Int.neg_mul,Int.mul_neg]

theorem scaled_norm (n : Int) (u : C) :
    norm (scale n u) = (n*n)*norm u := by
  have e (x : Int) : n*x*(n*x)=n*n*(x*x) := by
    rw [Int.mul_assoc,Int.mul_left_comm x,Int.mul_assoc]
  simp only [norm,scale,e,Int.mul_add,Int.mul_left_comm _ 3]

theorem square (u v : C) :
    times u (times (bar u) v) = scale (norm u) v := by
  simp [times,bar,scale,norm,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_neg,
        Int.neg_mul,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem square_rev (u v : C) :
    times (bar u) (times u v) = scale (norm u) v := by
  simpa only [bar_bar,bar_norm] using square (bar u) v

/-- Twice a weighted sum of the three phases 1, ω and conjugate ω.
    Reflection swaps the two valleys. -/
def vertex (mirror : Bool) (a b c : Int) : C :=
  let z := sum (scale a ⟨2,0⟩) (sum (scale b ⟨-1,1⟩) (scale c ⟨-1,-1⟩))
  if mirror then bar z else z

theorem zero_iff (m : Bool) (a b c : Int) :
    vertex m a b c = zero ↔ a=b ∧ b=c := by
  cases m <;> simp [vertex,scale,sum,bar,zero] <;> omega

/-- The two sectors may start with unequal real couplings on the
    bonds. Simultaneous vanishing at a regular corner removes them. -/
theorem corner (m : Bool) (J K L h k l : Int) :
    vertex m (J+h) (K+k) (L+l) = zero ∧
      vertex m (J-h) (K-k) (L-l) = zero ↔ J=K ∧ K=L ∧ h=k ∧ k=l := by
  rw [zero_iff,zero_iff]
  omega

/-- Dot products with the three unit bonds, each doubled. Their
    weighted sum is four times the linear term up to an overall phase. -/
def slope (m : Bool) (p : C) : C :=
  vertex m (2*p.re) (-p.re+3*p.im) (-p.re-3*p.im)

theorem isotropic (m : Bool) (p : C) :
    slope m p = scale 6 (if m then bar p else p) := by
  cases m <;> simp [slope,vertex,scale,sum,bar] <;> omega

/-- Off-diagonal, self-adjoint two-sublattice symbol. -/
def symbol (z : C) (wave : C × C) :=
  (times z wave.2, times (bar z) wave.1)

def stretch (w : Int) (wave : C × C) := (scale w wave.1,scale w wave.2)

theorem twice (z : C) (wave : C × C) :
    symbol z (symbol z wave) = stretch (norm z) wave := by
  simp [symbol,stretch,square,square_rev]

def factor (a : Int) (m : Bool) (p : C) := scale a (slope m p)

theorem factor_value (a : Int) (m : Bool) (p : C) :
    norm (factor a m p) = 36*(a*a)*norm p := by
  rw [factor,scaled_norm,isotropic,scaled_norm]
  have k : norm (if m then bar p else p) = norm p := by
    cases m <;> simp [bar_norm]
  rw [k,← Int.mul_assoc,Int.mul_comm (a*a)]; rfl

theorem characteristic (a : Int) (m : Bool) (p : C) (wave : C × C) :
    symbol (factor a m p) (symbol (factor a m p) wave) =
      stretch ((2*(speed a : Int))*(2*(speed a : Int))*norm p) wave := by
  rw [twice,factor_value]
  have t : 36*(a*a) = (2*(speed a : Int))*(2*(speed a : Int)) := by
    have e : 36*(a*a) = 2*(3*a)*(2*(3*a)) := by
      rw [← Int.mul_assoc 2 3,Int.mul_assoc (2*3) a, Int.mul_left_comm a,
          ← Int.mul_assoc (2*3) (2*3)]
      rfl
    rw [e]
    unfold speed
    rw [Int.natCast_mul]
    rcases Int.natAbs_eq a with i|i
    · conv => lhs; rw [i]
      rfl
    · conv => lhs; rw [i]
      simp [Int.mul_neg,Int.neg_mul]
  rw [t]

theorem norm_nonzero (p : C) (h : p ≠ zero) : norm p ≠ 0 := by
  have nonneg (a : Int) : 0 ≤ a*a := by
    by_cases pos : 0 ≤ a
    · exact Int.mul_nonneg pos pos
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have i := nonneg p.re
  have j := nonneg p.im
  intro e
  unfold norm at e
  have a : p.re = 0 := by
    have t := Int.mul_eq_zero.mp (show p.re*p.re=0 by omega)
    exact t.elim id id
  have b : p.im = 0 := by
    have t := Int.mul_eq_zero.mp (show p.im*p.im=0 by omega)
    exact t.elim id id
  apply h
  cases p
  simp_all [zero]

theorem symbol_equal (p : C) (live : p ≠ zero) (m n : Bool) (J h : Int) :
    norm (factor (J+h) m p) = norm (factor (J-h) n p) ↔ J*h=0 := by
  rw [factor_value,factor_value, ← Int.sub_eq_zero, ← Int.sub_mul, ← Int.mul_sub,
    Int.mul_eq_zero, Int.mul_eq_zero]
  have hn := norm_nonzero p live
  have s := intModel.difference J h (J+h) (J-h) rfl (by omega)
  omega

/-- Even a single nonzero test momentum suffices, if the comparison
    resolves the two characteristic forms separately on that mode. -/
theorem from_one_mode (p : C) (live : p ≠ zero) (m n : Bool) (J h : Int) :
    norm (factor (J+h) m p) = norm (factor (J-h) n p) ∧ creates J h ↔
       J=0 ∧ h≠0 := by
  rw [symbol_equal p live,Int.mul_eq_zero]
  change _ ∧ h≠0 ↔ _
  omega

theorem identify (p : C) (live : p ≠ zero) (m : Bool) (J K L h k l : Int) :
    vertex m (J+h) (K+k) (L+l) = zero ∧
      vertex m (J-h) (K-k) (L-l) = zero ∧
      norm (factor (J+h) m p) = norm (factor (J-h) m p) ∧
      creates J h ↔ J=0 ∧ K=0 ∧ L=0 ∧ h=k ∧ k=l ∧ h≠0 := by
  rw [← and_assoc,corner,from_one_mode p live]
  omega

end Cone
