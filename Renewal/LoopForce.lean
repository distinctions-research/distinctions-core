module

public import Flux

@[expose] public section

/-!
# How much asymmetry does a family of loops require?

Each edge label represents one reversible pair of moves. In the
application, h is the square root of stationary mass and f,g are
the forward and reverse square roots of rates. Clear common
denominators before using this integer certificate.

A visit has weight equal to the product of all previous reverse
factors and all subsequent forward factors. This removes division,
including at a zero rate. The sum of squared weights is the loop
cost. The force term is the difference of the two complete products.
A visit in either direction counts against the same physical edge.
-/

namespace LoopForce
open Seed

variable {V E : Type}

structure Graph (V E : Type) where
  h : V → Int
  src : E → V
  dst : E → V
  f : E → Int
  g : E → Int

abbrev Hop (E : Type) := E × Bool

variable (G : Graph V E)

def left (a : Hop E) := if a.2 then G.src a.1 else G.dst a.1
def right (a : Hop E) := if a.2 then G.dst a.1 else G.src a.1
def up (a : Hop E) := if a.2 then G.f a.1 else G.g a.1
def down (a : Hop E) := if a.2 then G.g a.1 else G.f a.1
def delta (a : Hop E) :=
  up G a * G.h (left G a) - down G a * G.h (right G a)
def defect (e : E) := G.f e * G.h (G.src e) - G.g e * G.h (G.dst e)

theorem orientation_free (a : Hop E) : sq (delta G a) = sq (defect G a.1) := by
  rcases a with ⟨e,b⟩
  cases b
  · have h : delta G (e,false) = -defect G e := by
      simp [delta,defect,up,down,left,right]; omega
    rw [h,sq,Int.neg_mul_neg]
    rfl
  · rfl

inductive Walk : V → List (Hop E) → V → Prop where
  | stop (x : V) : Walk x [] x
  | step (a : Hop E) {as : List (Hop E)} {y : V} :
    Walk (right G a) as y → Walk (left G a) (a :: as) y

def prod (f : Hop E → Int) : List (Hop E) → Int
  | [] => 1
  | a :: as => f a * prod f as

def weighted (p : Int) : List (Hop E) → List (Int × Hop E)
  | [] => []
  | a :: as =>
    (p * prod (up G) as, a) :: weighted (p * down G a) as

theorem loop_telescope {x y : V} {as : List (Hop E)} (w : Walk G x as y) (p : Int) :
    pair (weighted G p as) Prod.fst (fun z => delta G z.2) =
      p * (prod (up G) as * G.h x - prod (down G) as * G.h y) := by
  induction w generalizing p with
  | stop x => simp [prod,weighted,pair,S]
  | @step a as y _ ih =>
    unfold pair at ih ⊢
    rw [weighted,sum_cons,ih,prod,prod]
    dsimp only
    unfold delta
    simp only [Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    omega

structure Tour where
  start : V
  path : List (Hop E)
  closed : Walk G start path start

def cost (c : Tour G) := Q (weighted G 1 c.path) Prod.fst
def force (c : Tour G) := prod (up G) c.path - prod (down G) c.path
def visits (c : Tour G) := c.path.map Prod.fst

theorem visit_defect (p : Int) (as : List (Hop E)) :
    Q (weighted G p as) (fun z => delta G z.2) =
      Q (as.map Prod.fst) (defect G) := by
  induction as generalizing p with
  | nil => rfl
  | cons a as ih =>
    simp only [Q,weighted,List.map_cons,sum_cons,orientation_free] at ih ⊢
    rw [ih]

theorem one_tour (c : Tour G) :
    sq (force G c) * sq (G.h c.start) ≤ cost G c * Q (visits G c) (defect G) := by
  have h := cs (weighted G 1 c.path) Prod.fst (fun z => delta G z.2)
  rw [loop_telescope G c.closed,Int.one_mul,← Int.sub_mul,product_sq,visit_defect] at h
  exact h

theorem join_sum {A : Type} (xs ys : List A) (f : A → Int) :
    S (xs ++ ys) f = S xs f + S ys f := by
  induction xs with
  | nil => simp [S]
  | cons x xs ih =>
    rw [List.cons_append,sum_cons,sum_cons,ih,Int.add_assoc]

theorem visit_total (cs : List (Tour G)) :
    S cs (fun c => Q (visits G c) (defect G)) =
      Q (cs.flatMap (visits G)) (defect G) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [sum_cons,ih,List.flatMap_cons]
    unfold Q
    rw [join_sum]

variable [DecidableEq E]

def hits (e : E) (xs : List E) := S xs (fun x => if x = e then 1 else 0)

theorem hits_positive (e : E) (xs : List E) :
    0 ≤ hits e xs ∧ (e ∈ xs → 1 ≤ hits e xs) := by
  induction xs with
  | nil => simp [hits,S]
  | cons a xs ih =>
    simp only [hits,sum_cons,List.mem_cons] at ih ⊢
    by_cases h : a = e
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      exact ⟨by omega,fun hx => by
        have k := ih.2 (hx.resolve_left (Ne.symm h))
        omega⟩

theorem hit_exchange (xs ys : List E) (f : E → Int) :
    S xs (fun x => hits x ys * sq (f x)) =
      S ys (fun y => hits y xs * sq (f y)) := by
  induction xs with
  | nil =>
    have z (e : E) : hits e [] = 0 := rfl
    have u (f : E → Int) : S [] f = 0 := rfl
    simp only [u,z,Int.zero_mul,sum_const,Int.mul_zero]
  | cons x xs ih =>
    have h (y : E) : hits y (x::xs) * sq (f y) =
        sq (f x) * (if y = x then 1 else 0) + hits y xs * sq (f y) := by
      unfold hits
      rw [sum_cons,Int.add_mul]
      by_cases e : x = y
      · simp [e]
      · simp [e,Ne.symm e]
    rw [sum_cons,ih]
    simp only [h,sum_add,sum_mul]
    rw [Int.mul_comm (hits x ys)]
    rfl

/-- K counts visits, including repeated moves inside a single loop.
The inventory may contain unused edges. -/
theorem overlap_bound (xs es : List E) (f : E → Int) (K : Int)
    (covered : ∀ e ∈ xs, e ∈ es)
    (cap : ∀ e ∈ es, hits e xs ≤ K) :
    Q xs f ≤ K * Q es f := by
  have h : Q xs f ≤ S xs (fun x => hits x es * sq (f x)) := by
    apply sum_le
    intro x hx
    have b := Int.mul_le_mul_of_nonneg_right
      ((hits_positive x es).2 (covered x hx)) (sq_nn (f x))
    rwa [Int.one_mul] at b
  rw [hit_exchange] at h
  apply Int.le_trans h
  unfold Q
  rw [← sum_mul]
  exact sum_le _ (fun e he => Int.mul_le_mul_of_nonneg_right (cap e he) (sq_nn _))

def required (c : Tour G) := sq (force G c) * sq (G.h c.start)

/-- Sum over arbitrary anchors and loop lengths. Each loop has its
own force. A common upper bound B pays for its squared coefficients. -/
theorem loop_family (cs : List (Tour G)) (es : List E) (B K : Int)
    (nonneg : 0 ≤ B)
    (weights : ∀ c ∈ cs, cost G c ≤ B)
    (covered : ∀ e ∈ cs.flatMap (visits G), e ∈ es)
    (cap : ∀ e ∈ es, hits e (cs.flatMap (visits G)) ≤ K) :
    S cs (required G) ≤ B * (K * Q es (defect G)) := by
  have h : S cs (required G) ≤ S cs (fun c => B * Q (visits G c) (defect G)) := by
    apply sum_le
    intro c hc
    exact Int.le_trans (one_tour G c)
      (Int.mul_le_mul_of_nonneg_right (weights c hc) (Q_nn _ _))
  rw [sum_mul,visit_total] at h
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_left
    (overlap_bound _ _ _ K covered cap) nonneg)

/-- The analytic edge inequality is an explicit input. In the
stationary application production is the total entropy production,
which equals the cycle affinity times the net pivot current. -/
theorem force_production (cs : List (Tour G)) (es : List E) (B K F production : Int)
    (nb : 0 ≤ B) (nk : 0 ≤ K)
    (weights : ∀ c ∈ cs, cost G c ≤ B)
    (drive : ∀ c ∈ cs, F ≤ sq (force G c))
    (covered : ∀ e ∈ cs.flatMap (visits G), e ∈ es)
    (cap : ∀ e ∈ es, hits e (cs.flatMap (visits G)) ≤ K)
    (edge_bound : 4 * Q es (defect G) ≤ production) :
    4 * (F * Q cs (fun c => G.h c.start)) ≤ B * (K * production) := by
  have h : F * Q cs (fun c => G.h c.start) ≤ S cs (required G) := by
    unfold Q
    rw [← sum_mul]
    apply sum_le
    intro c hc
    exact Int.mul_le_mul_of_nonneg_right (drive c hc) (sq_nn _)
  have k := Int.le_trans h (loop_family G cs es B K nb weights covered cap)
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left k (show (0:Int) ≤ 4 by decide))
  rw [Int.mul_left_comm 4 B,Int.mul_left_comm 4 K]
  exact Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul_of_nonneg_left edge_bound nk) nb

/-- A common ratio A/B permits arbitrary variation of the products
from one loop to another. For positive rates, dividing each local
comparison by the squared reverse product gives the usual comparison
of (exp(-affinity/2)-1)² with a sum of suffix ratios. -/
theorem ratio_family (cs : List (Tour G)) (es : List E) (A B K : Int)
    (na : 0 ≤ A) (nb : 0 ≤ B)
    (live : ∀ c ∈ cs, 0 < sq (force G c))
    (price : ∀ c ∈ cs, A * cost G c ≤ B * sq (force G c))
    (covered : ∀ e ∈ cs.flatMap (visits G), e ∈ es)
    (cap : ∀ e ∈ es, hits e (cs.flatMap (visits G)) ≤ K) :
    A * Q cs (fun c => G.h c.start) ≤ B * (K * Q es (defect G)) := by
  have h : A * Q cs (fun c => G.h c.start) ≤
      S cs (fun c => B * Q (visits G c) (defect G)) := by
    unfold Q
    rw [← sum_mul]
    apply sum_le
    intro c hc
    apply Int.le_of_mul_le_mul_left _ (live c hc)
    have l := Int.mul_le_mul_of_nonneg_right (price c hc) (Q_nn (visits G c) (defect G))
    rw [Int.mul_assoc,Int.mul_assoc] at l
    rw [Int.mul_left_comm (sq (force G c)) A,Int.mul_left_comm (sq (force G c)) B]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (one_tour G c)
      na) l
  rw [sum_mul,visit_total] at h
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_left
    (overlap_bound _ _ _ K covered cap) nb)

/-- Reindex visits by step number. If each step can recover the anchor
from a directed edge, each physical label is used at most twice per
step. For fifteen steps this gives the overlap constant thirty. -/
theorem overlap_columns (e : E) (columns : List (List E)) (xs : List E)
    (order : xs.Perm columns.flatten)
    (each : ∀ col ∈ columns, hits e col ≤ 2) :
    hits e xs ≤ 2 * (columns.length : Int) := by
  have shuffle {ys zs : List E} (p : ys.Perm zs) : hits e ys = hits e zs := by
    induction p with
    | nil => rfl
    | cons x h ih => simp only [hits,sum_cons] at ih ⊢; rw [ih]
    | swap a b ys => simp only [hits,sum_cons]; omega
    | trans h k ih ik => exact ih.trans ik
  rw [shuffle order]
  clear order
  induction columns with
  | nil => simp [hits,S]
  | cons col cols ih =>
    have a := each col List.mem_cons_self
    have b := ih (fun l hl => each l (List.mem_cons_of_mem _ hl))
    unfold hits at a b ⊢
    rw [List.flatten_cons,join_sum,List.length_cons,Int.natCast_succ]
    omega

def net (e : E) := sq (G.f e * G.h (G.src e)) - sq (G.g e * G.h (G.dst e))
def drop (φ : V → Int) (e : E) := φ (G.src e) - φ (G.dst e)
def Stationary (es : List E) := ∀ φ, pair es (net G) (drop G φ) = 0

omit [DecidableEq E] in
/-- A finite certificate can bound the needed local forces directly,
without evaluating logarithms. Given real rates, the usual verification
uses (x-y) log(x/y) ≥ 4(√x-√y)² and the decomposition of the log ratio
as affinity times score plus a potential drop. D is a common scale for
the supplied force bounds. -/
theorem edge_certificate (es : List E) (P : E → Int) (φ : V → Int) (α D : Int)
    (steady : Stationary G es)
    (local_bound : ∀ e ∈ es, 4 * D * sq (defect G e) ≤
      net G e * (α * P e + drop G φ e)) :
    4 * D * Q es (defect G) ≤ α * pair es (net G) P := by
  have h := sum_le es local_bound
  have t := steady φ
  have commute (e : E) : net G e * (α * P e) = α * (net G e * P e) := by ac_rfl
  unfold pair at t
  simp only [Int.mul_add,commute,sum_add,sum_mul,t,Int.add_zero] at h
  exact h

theorem driven_current (cs : List (Tour G)) (es : List E) (P : E → Int)
    (φ : V → Int) (α D A B K : Int)
    (nd : 0 ≤ D) (na : 0 ≤ A) (nb : 0 ≤ B) (nk : 0 ≤ K)
    (steady : Stationary G es)
    (local_bound : ∀ e ∈ es, 4 * D * sq (defect G e) ≤
      net G e * (α * P e + drop G φ e))
    (live : ∀ c ∈ cs, 0 < sq (force G c))
    (price : ∀ c ∈ cs, A * cost G c ≤ B * sq (force G c))
    (covered : ∀ e ∈ cs.flatMap (visits G), e ∈ es)
    (cap : ∀ e ∈ es, hits e (cs.flatMap (visits G)) ≤ K) :
    4 * D * (A * Q cs (fun c => G.h c.start)) ≤ B * (K * (α * pair es (net G) P)) := by
  have h := ratio_family G cs es A B K na nb live price covered cap
  have b := edge_certificate G es P φ α D steady local_bound
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left h
    (Int.mul_nonneg (show (0:Int) ≤ 4 by decide) nd))
  rw [Int.mul_left_comm (4*D) B,Int.mul_left_comm (4*D) K]
  exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left b nk) nb

end LoopForce
