module

public import TrafficOverlap
public import RenewalLaw

@[expose] public section

/-!
# One circulation measured by two kinds of intervention

The list repeats edges to express rational weights. On an oriented edge
the normalized flow h is the current divided by its weight. Balance
means h is orthogonal to every gradient. A potential includes endpoint
changes in the drive. There is no need to solve for it in this certificate.
The conversion from log ratios to real-valued conductances is separate.
-/
namespace Mobility
open Seed Traffic
variable {E V : Type}

structure Graph (E V : Type) where
  edges : List E
  tail : E → V
  head : E → V

variable (G : Graph E V)

def grad (f : V → Int) (e : E) := f (G.head e) - f (G.tail e)

def steady (h : E → Int) := ∀ f, pair G.edges (grad G f) h = 0

theorem conservation (P F R h : E → Int) (D : V → Int)
    (s : steady G h) (link : ∀ e, grad G D e = 2*P e - F e + R e) :
    pair G.edges F h = 2*pair G.edges P h + pair G.edges R h := by
  have eq := s D
  rw [funext link] at eq
  simp only [pair,Int.add_mul,Int.sub_mul,Int.mul_assoc,sum_add,sum_sub,sum_mul] at eq ⊢
  omega

/-- The potential vD can be absorbed into the stationarity potential.
A defect in the group-count identity survives with coefficient v. -/
theorem reduce (P F R : E → Int) (D f : V → Int) (u v : Int)
    (link : ∀ e, grad G D e = 2*P e-F e+R e) (e : E) :
    u*P e + v*F e - grad G f e =
    (u+2*v)*P e + v*R e - grad G (fun i => f i+v*D i) e := by
  have l : F e = 2*P e + R e - grad G D e := by rw [link]; omega
  rw [l]; unfold grad; renewal_poly

theorem power (P h : E → Int) (f : V → Int) (A : Int)
    (s : steady G h) (ohm : ∀ e, h e = A*P e-grad G f e) :
    Q G.edges h = A*pair G.edges P h := by
  change pair G.edges h h = _
  exact calc
    _ = pair G.edges (fun e => A*P e-1*grad G f e) h := by
      apply congrArg (fun r => pair G.edges r h)
      funext e
      simp only [Int.one_mul]; exact ohm e
    _ = _ := by rw [pair_first,s f]; simp

theorem excess (P h : E → Int) (f g : V → Int) (A : Int)
    (s : steady G h) (ohm : ∀ e, h e = A*P e-grad G f e) :
    Q G.edges (fun e => A*P e-grad G g e) =
      A*pair G.edges P h + Q G.edges (grad G (fun i => f i-g i)) := by
  have e : (fun a => A*P a-grad G g a) =
      fun a => h a + grad G (fun i => f i-g i) a := by
    funext a
    rw [ohm]; dsimp only [grad]; omega
  rw [e,Q_add,power G P h f A s ohm,commute_pair G.edges h _,s]
  omega

theorem minimum (P h : E → Int) (f g : V → Int) (A : Int)
    (s : steady G h) (ohm : ∀ e, h e = A*P e-grad G f e) :
    A*pair G.edges P h ≤ Q G.edges (fun e => A*P e-grad G g e) := by
  rw [excess G P h f g A s ohm]
  exact Int.le_add_of_nonneg_right (Q_nn _ _)

/-- At any force the residual current cannot overspend the two
channels' joint quadratic budget. P and F have disjoint support or
zero weighted inner product. -/
theorem joint_cost (xs : List E) (P F h : E → Int)
    (orth : pair xs P F = 0) (locked : pair xs F h = 2*pair xs P h) :
    (4*Q xs P + Q xs F)*sq (pair xs P h) ≤ Q xs P*Q xs F*Q xs h := by
  let a := Q xs P
  let b := Q xs F
  let j := pair xs P h
  let t := fun e => b*P e - (-(2*a))*F e
  have th : pair xs t h = (2*2*a+b)*j := by
    unfold t; rw [pair_first,locked]; unfold j; renewal_poly
  have tt : Q xs t = (2*2*a+b)*(a*b) := by
    unfold t; rw [Q_sub]
    have eq (e : E) : b * P e * (-(2*a) * F e) = b * (-(2*a)) * (P e * F e) := by ac_rfl
    have ort : S xs (fun e => P e * F e) = 0 := orth
    simp only [Q,pair,product_sq,eq,sum_mul,ort]
    change sq b*a + sq (-(2*a))*b - 2*(b * -(2*a)*0) = _
    unfold sq; renewal_poly
  have c := cs xs t h
  rw [tt,th,product_sq] at c
  have ha : 0 ≤ a := Q_nn _ _
  have hb : 0 ≤ b := Q_nn _ _
  change (2*2*a+b)*sq j ≤ a*b*Q xs h
  by_cases pos : 0 < 4*a+b
  · unfold sq at c
    rw [Int.mul_assoc,Int.mul_assoc (2*2*a+b) (a*b)] at c
    exact Int.le_of_mul_le_mul_left c pos
  · have za : a = 0 := by omega
    have zb : b = 0 := by omega
    simp [za,zb]

end Mobility
