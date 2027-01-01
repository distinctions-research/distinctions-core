module

public import ConeAlgebra
public import Flux

@[expose] public section

/-!
# When localized packets can still deliver a sign

Each receiver is one parity block. A block that can meet the first
packet's radial shell belongs to the first region. When the shells
are sufficiently far apart, every such block misses the second shell.
The tracial formula and the packet tail bounds are physical inputs.
-/
namespace Cone.Delivery
open Seed

structure Port where
  r : Nat
  p : Int
  q : Int

def hit (center width : Nat) (x : Port) : Prop :=
  x.r ≤ center+width ∧ center ≤ x.r+width

instance (c w : Nat) (x : Port) : Decidable (hit c w x) := by
  unfold hit; infer_instance

def left (J h : Int) (t : Nat) := speed (J+h)*t
def right (J h : Int) (t : Nat) := speed (J-h)*t

theorem separate (J h : Int) (t w v : Nat)
    (far : w+v < gap J h * t) (x : Port) (p : hit (left J h t) w x) :
    ¬ hit (right J h t) v x := by
  intro q
  have k := Int.natAbs_mul ((speed (J+h) : Int) - (speed (J-h) : Int)) t
  rw [Int.sub_mul,← Int.natCast_mul,← Int.natCast_mul,show (t:Int).natAbs = t by rfl] at k
  unfold hit left at p
  unfold hit right at q
  unfold gap at far
  omega

def keep (c w : Nat) (f : Port → Int) (x : Port) := if hit c w x then f x else 0
def out (c w : Nat) (f : Port → Int) (x : Port) := if hit c w x then 0 else f x

variable {xs : List Port}

theorem total (c w : Nat) (f : Port → Int) :
    S xs (keep c w f) + S xs (out c w f) = S xs f := by
  rw [← sum_add]
  have h : (fun x => keep c w f x + out c w f x) = f := by
    funext x; unfold keep out; split <;> omega
  rw [h]

theorem nonneg {f : Port → Int} (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ S xs f := by
  have t := sum_le xs (f:=fun _ => 0) h
  rw [sum_const,Int.mul_zero] at t
  exact t

theorem one_le {f : Port → Int} (h : ∀ x ∈ xs, 0 ≤ f x) {x : Port} (e : x ∈ xs) :
    f x ≤ S xs f := by
  induction xs with
  | nil => simp at e
  | cons y ys ih =>
    have pos := h y (by simp)
    have tail : ∀ z ∈ ys, 0 ≤ f z := fun z a => h z (List.mem_cons_of_mem y a)
    rw [sum_cons]
    rcases List.mem_cons.mp e with rfl|a
    · have := nonneg tail; omega
    · have := ih tail a; omega

theorem diagonal {f g : Port → Int} (hf : ∀ x ∈ xs, 0 ≤ f x)
    (hg : ∀ x ∈ xs, 0 ≤ g x) :
    S xs (fun x => f x*g x) ≤ S xs f * S xs g := by
  rw [← sum_mul]
  exact sum_le xs (fun x e => Int.mul_le_mul_of_nonneg_right (one_le hf e) (hg x e))

def overlap (xs : List Port) := S xs (fun x => x.p*x.q)

def bound (M a b : Int) := (M-a)*b + a*(M-b)


structure Flight (xs : List Port) (J h : Int) (t w v : Nat) (M a b : Int) : Prop where
  first : ∀ x ∈ xs, 0 ≤ x.p
  second : ∀ x ∈ xs, 0 ≤ x.q
  pSum : S xs Port.p = M
  qSum : S xs Port.q = M
  pLeak : S xs (out (left J h t) w Port.p) ≤ a
  qLeak : S xs (out (right J h t) v Port.q) ≤ b

theorem monotone (M u v a b : Int) (h : u ≤ a) (k : v ≤ b)
    (p : 2*a ≤ M) (q : 2*b ≤ M) : bound M u v ≤ bound M a b := by
  have pos := Int.mul_nonneg (show 0 ≤ a-u by omega) (show 0 ≤ M-2*v by omega)
  have pos' := Int.mul_nonneg (show 0 ≤ b-v by omega) (show 0 ≤ M-2*a by omega)
  have e (x : Int) : 2*x=x+x := by omega
  unfold bound
  simp only [e, Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_comm] at pos pos' ⊢
  omega

variable {J h M a b : Int} {t w v : Nat}

theorem split_bound (f : Flight xs J h t w v M a b) (c r : Nat) :
    overlap xs ≤ bound M (S xs (out c r Port.p)) (S xs (keep c r Port.q)) := by
  have ineq := diagonal (xs:=xs) (f:=keep c r Port.p) (g:=keep c r Port.q)
    (fun x e => by unfold keep; split; exact f.first x e; omega)
    (fun x e => by unfold keep; split; exact f.second x e; omega)
  have outq := diagonal (xs:=xs) (f:=out c r Port.p) (g:=out c r Port.q)
    (fun x e => by unfold out; split; omega; exact f.first x e)
    (fun x e => by unfold out; split; omega; exact f.second x e)
  have hp := total (xs:=xs) c r Port.p
  have hq := total (xs:=xs) c r Port.q
  rw [f.pSum] at hp
  rw [f.qSum] at hq
  have k := Int.add_le_add ineq outq
  have point : (fun x => keep c r Port.p x * keep c r Port.q x +
      out c r Port.p x * out c r Port.q x) = fun x => x.p*x.q := by
    funext x; unfold keep out; split <;> simp
  rw [← sum_add,point] at k
  rw [bound,show M - S xs (out c r Port.p) = S xs (keep c r Port.p) by omega,
      show M - S xs (keep c r Port.q) = S xs (out c r Port.q) by omega]
  exact k


theorem tracial (f : Flight xs J h t w v M a b) (far : w+v < gap J h * t)
    (p : 2*a ≤ M) (q : 2*b ≤ M) :
    overlap xs ≤ bound M a b := by
  apply Int.le_trans (split_bound f (left J h t) w)
  apply monotone _ _ _ _ _ f.pLeak _ p q
  apply Int.le_trans _ f.qLeak
  apply sum_le
  intro x e
  unfold keep out
  by_cases d : hit (left J h t) w x
  · rw [ite_eq_left d,ite_eq_right (separate J h t w v far x d)]
    exact Int.le_refl _
  · rw [ite_eq_right d]
    split
    · omega
    · exact f.second x e

/-- Any larger tracial bias requires a receiver that can touch both
    outgoing shells, in the sense of radial resolution. -/
theorem price (f : Flight xs J h t w v M a b)
    (p : 2*a ≤ M) (q : 2*b ≤ M) (high : bound M a b < overlap xs) :
    6*min J.natAbs h.natAbs * t ≤ w+v := by
  rw [← exact_gap]
  exact Nat.le_of_not_lt (fun far => by have := tracial f far p q; omega)

/-- If the uncertainty is below one coupling unit over this flight,
    recovery plus creation selects pure conversion. -/
theorem select (f : Flight xs J h t w v M a b) (p : 2*a ≤ M) (q : 2*b ≤ M)
    (high : bound M a b < overlap xs) (resolved : w+v < 6*t)
    (start : creates J h) : common J h ∧ J=0 ∧ h≠0 := by
  have zeroMin : min J.natAbs h.natAbs = 0 := by
    apply Classical.byContradiction
    intro d
    have e := Nat.mul_le_mul_right t
      (show 6 ≤ 6*min J.natAbs h.natAbs by omega)
    have := price f p q high
    omega
  have sel : J = 0 ∧ h ≠ 0 := by
    change h ≠ 0 at start
    rw [Nat.min_def] at zeroMin
    split at zeroMin <;> omega
  exact ⟨((selection J h).mpr sel).1,sel⟩

/-- Sharp for an unrestricted pair of mass profiles with these tails. -/
def twoBlocks (J h : Int) (t : Nat) (M a b : Int) : List Port :=
  [⟨left J h t,M-a,b⟩,⟨right J h t,a,M-b⟩]

theorem tight (J h : Int) (t w v : Nat) (M a b : Int)
    (p : 0 ≤ a) (q : 0 ≤ b) (small : 2*a ≤ M) (tiny : 2*b ≤ M)
    (far : w+v < gap J h*t) :
    Flight (twoBlocks J h t M a b) J h t w v M a b ∧
      overlap (twoBlocks J h t M a b) = bound M a b := by
  have ll : hit (left J h t) w ⟨left J h t,M-a,b⟩ := by simp [hit]
  have rr : hit (right J h t) v ⟨right J h t,a,M-b⟩ := by simp [hit]
  have lr := separate J h t w v far _ ll
  have rl : ¬ hit (left J h t) w ⟨right J h t,a,M-b⟩ :=
    fun c => separate J h t w v far _ c rr
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
    simp [twoBlocks,overlap,S,bound,out,ll,rr,lr,rl] <;> omega

/-- The all-background sign bound needs only one block's product.
    The asserted inequality also applies to arbitrary tail sizes. -/
theorem guaranteed (f : Flight xs J h t w v M a b) (far : w+v < gap J h*t)
    (x : Port) (e : x ∈ xs) : x.p*x.q ≤ M * max a b := by
  have up := one_le f.first e
  have uq := one_le f.second e
  rw [f.pSum] at up
  rw [f.qSum] at uq
  have pp := f.first x e
  have pq := f.second x e
  by_cases near : hit (left J h t) w x
  · have k := one_le (xs:=xs) (f:=out (right J h t) v Port.q)
      (fun y i => by unfold out; split; omega; exact f.second y i) e
    unfold out at k
    rw [ite_eq_right (separate J h t w v far x near)] at k
    have endq := Int.le_trans k f.qLeak
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right up pq)
      (Int.mul_le_mul_of_nonneg_left (Int.le_trans endq (Int.le_max_right _ _)) (by omega))
  · have k := one_le (xs:=xs) (f:=out (left J h t) w Port.p)
      (fun y i => by unfold out; split; omega; exact f.first y i) e
    unfold out at k
    rw [ite_eq_right near] at k
    have endp := Int.le_trans k f.pLeak
    rw [Int.mul_comm x.p]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right uq pp)
      (Int.mul_le_mul_of_nonneg_left (Int.le_trans endp (Int.le_max_left _ _)) (by omega))

theorem from_block (f : Flight xs J h t w v M a b)
    (visible : ∃ x ∈ xs, M * max a b < x.p*x.q) :
    6*min J.natAbs h.natAbs * t ≤ w+v := by
  rw [← exact_gap]
  obtain ⟨x,e,u⟩ := visible
  exact Nat.le_of_not_lt (fun far => by have := guaranteed f far x e; omega)

end Cone.Delivery
