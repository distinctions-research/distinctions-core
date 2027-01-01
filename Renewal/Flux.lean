module

public import Std

@[expose] public section

/-!
# Edge currents as finite certificates for the memory of a directed event

The vertex list represents an unnormalized stationary measure. Each entry
of bonds has unit stationary flow in each direction. Stays have a guaranteed
part H per vertex copy and an arbitrary additional list. Multiplicity allows
rational weights, including parallel labeled transitions. Tests range over
all functions, so the weak equations can be read one site at a time.

All quantities are integers after clearing a single denominator on a finite
time window. For example, for an event selecting m oriented bonds, J is
initially L on each selected bond and zero elsewhere, orienting the list
to match the event. D u is the signed endpoint imbalance of J relative to
the vertex list. Thus D u / (L m) is the difference of the two post-event
probability masses per vertex copy. No averaging over future successes.
-/

namespace Seed

variable {V : Type}

def S (xs : List V) (f : V → Int) : Int := (xs.map f).sum
def sq (a : Int) := a*a
def Q (xs : List V) (f : V → Int) := S xs (fun x => sq (f x))
def pair (xs : List V) (f g : V → Int) := S xs (fun x => f x * g x)

theorem twice (a : Int) : 2*a = a+a := by omega
theorem sq_nn (a : Int) : 0 ≤ sq a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem sum_cons (x : V) (xs : List V) (f : V → Int) :
    S (x::xs) f = f x + S xs f := by simp [S]

theorem sum_add (xs : List V) (f g : V → Int) :
    S xs (fun x => f x + g x) = S xs f + S xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sum_cons,sum_cons,sum_cons,ih]; omega

theorem sum_sub (xs : List V) (f g : V → Int) :
    S xs (fun x => f x - g x) = S xs f - S xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sum_cons,sum_cons,sum_cons,ih]; omega

theorem sum_mul (xs : List V) (k : Int) (f : V → Int) :
    S xs (fun x => k * f x) = k * S xs f := by
  induction xs with
  | nil => simp [S]
  | cons x xs ih => rw [sum_cons,sum_cons,ih,Int.mul_add]

theorem sum_const (xs : List V) (c : Int) :
    S xs (fun _ => c) = (xs.length : Int)*c := by
  induction xs with
  | nil => simp [S]
  | cons x xs ih =>
    rw [sum_cons,ih,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

theorem sum_le (xs : List V) {f g : V → Int}
    (h : ∀ x ∈ xs, f x ≤ g x) : S xs f ≤ S xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a xs ih =>
    rw [sum_cons,sum_cons]
    exact Int.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem Q_nn (xs : List V) (f : V → Int) : 0 ≤ Q xs f := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => unfold Q; rw [sum_cons]; exact Int.add_nonneg (sq_nn _) ih

theorem product_sq (a b : Int) : sq (a*b) = sq a * sq b := by unfold sq; ac_rfl

theorem polarized (a b : Int) : sq (a+b) = sq a + sq b + 2*(a*b) := by
  rw [twice]
  simp only [sq,Int.add_mul,Int.mul_add,Int.mul_comm]
  omega

theorem difference_sq (a b : Int) : sq (a-b) = sq a + sq b - 2*(a*b) := by
  rw [twice]
  simp only [sq,Int.sub_mul,Int.mul_sub,Int.mul_comm]
  omega

theorem Q_sub (xs : List V) (f g : V → Int) :
    Q xs (fun x => f x - g x) = Q xs f + Q xs g - 2*pair xs f g := by
  unfold Q pair
  simp only [difference_sq,sum_sub,sum_add,sum_mul]

theorem Q_add (xs : List V) (f g : V → Int) :
    Q xs (fun x => f x + g x) = Q xs f + Q xs g + 2*pair xs f g := by
  unfold Q pair
  simp only [polarized,sum_add,sum_mul]

theorem linear_sq (xs : List V) (f g : V → Int) (a b : Int) :
    2*(a*b*pair xs f g) ≤ sq a * Q xs f + sq b * Q xs g := by
  have h := Q_nn xs (fun x => a*f x - b*g x)
  rw [Q_sub] at h
  have eq (x : V) : a*f x*(b*g x) = a*b*(f x*g x) := by ac_rfl
  simp only [Q, pair, product_sq, eq, sum_mul] at h ⊢
  omega

theorem cs (xs : List V) (f g : V → Int) :
    sq (pair xs f g) ≤ Q xs f * Q xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    have h := linear_sq xs f g (g x) (f x)
    rw [Int.mul_comm (g x) (f x)] at h
    change sq (f x * g x + pair xs f g) ≤ (sq (f x) + Q xs f) * (sq (g x) + Q xs g)
    rw [polarized,product_sq,Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm (Q xs f) (sq (g x))]
    omega

/-- Separate physical channels may have identical endpoints. -/
structure Edge (V : Type) where
  source : V
  target : V
  label : Nat

structure Network (V : Type) where
  sites : List V
  bonds : List (Edge V)
  rest : List V
  D : Int
  H : Int
  positive : 0 < D
  holding : 0 ≤ H
  balance : ∀ f : V → Int,
    S bonds (fun e => f e.1 + f e.2) + S rest f + H*S sites f = D*S sites f

def grad (f : V → Int) (e : Edge V) := f e.2 - f e.1
def plus (f : V → Int) (e : Edge V) := f e.2 + f e.1

namespace Network

variable (G : Network V)

/-- One tick. Both orientations and every stay contribute to the new law. -/
def Tick (u v : V → Int) : Prop := ∀ f,
  G.D * pair G.sites v f = S G.bonds (fun e => u e.1 * f e.2 + u e.2 * f e.1)
    + pair G.rest u f + G.H * pair G.sites u f

def Carries (J : Edge V → Int) (u : V → Int) : Prop :=
  ∀ f, pair G.bonds J (grad f) = G.D * pair G.sites u f

def update (J : Edge V → Int) (u : V → Int) : Edge V → Int := fun e => J e - grad u e

variable {G} {u v : V → Int} {J : Edge V → Int}

theorem weak (t : G.Tick u v) (f : V → Int) :
    G.D * pair G.sites v f = G.D * pair G.sites u f - pair G.bonds (grad u) (grad f) := by
  have link (e : Edge V) : grad u e * grad f e =
      (u e.1*f e.1 + u e.2*f e.2) - (u e.1*f e.2 + u e.2*f e.1) := by
    simp only [grad,Int.sub_mul,Int.mul_sub]
    omega
  have h := G.balance (fun x => u x*f x)
  rw [t]
  unfold pair
  simp only [link,sum_sub]
  omega

theorem carry_next (c : G.Carries J u) (t : G.Tick u v) : G.Carries (update J u) v := by
  intro f
  rw [weak t]
  have h := c f
  unfold pair at *
  simp only [update, Int.sub_mul, sum_sub]
  rw [h]

theorem loss (c : G.Carries J u) :
    Q G.bonds J - Q G.bonds (update J u) =
      2*(G.H * Q G.sites u) + 2*Q G.rest u + Q G.bonds (plus u) := by
  have a := c u
  have b := G.balance (fun x => sq (u x))
  have k (e : Edge V) : sq (grad u e) + sq (plus u e) =
      2*(sq (u e.1) + sq (u e.2)) := by
    rw [grad,plus,polarized,difference_sq]; omega
  have m : Q G.bonds (grad u) + Q G.bonds (plus u) =
      2*S G.bonds (fun e => sq (u e.1) + sq (u e.2)) := by
    unfold Q
    rw [← sum_add]
    simp only [k,sum_mul]
  change pair G.bonds J (grad u) = G.D * Q G.sites u at a
  change _ + Q G.rest u + G.H*Q G.sites u = G.D * Q G.sites u at b
  unfold update
  rw [Q_sub,a]
  omega

/-- This subtracts exactly the potentially oscillating part of the budget. -/
def reserve (G : Network V) (J : Edge V → Int) (u : V → Int) :=
  2*Q G.bonds J - G.D*Q G.sites u

theorem reserve_nn (c : G.Carries J u) : 0 ≤ G.reserve J u := by
  have a := loss c
  have b := Q_nn G.bonds (fun e => J e + update J u e)
  have h := Int.mul_nonneg G.holding (Q_nn G.sites u)
  have r := Q_nn G.rest u
  have q := Q_nn G.bonds (plus u)
  have j := c u
  change pair G.bonds J (grad u) = G.D * Q G.sites u at j
  have p : pair G.bonds J (update J u) = Q G.bonds J - pair G.bonds J (grad u) := by
    unfold pair Q sq update
    simp only [Int.mul_sub,sum_sub]
  rw [Q_add,p,j] at b
  unfold reserve
  omega

theorem reserve_step (c : G.Carries J u) (t : G.Tick u v) :
    G.reserve J u - G.reserve (update J u) v =
      G.D * Q G.sites (fun x => u x + v x) := by
  have h := weak t u
  change G.D * pair G.sites v u = G.D * Q G.sites u - Q G.bonds (grad u) at h
  have j := c u
  change pair G.bonds J (grad u) = G.D * Q G.sites u at j
  have k : pair G.sites u v = pair G.sites v u := by simp only [pair,Int.mul_comm]
  unfold reserve update
  rw [Q_sub,j,Q_add,k]
  simp only [Int.mul_add,Int.mul_sub,twice]
  omega

end Network
end Seed
