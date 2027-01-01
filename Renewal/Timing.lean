module

public import Lifetime

@[expose] public section

/-!
# When does a random delay destroy the parity record?

The weight list is in ascending order of the possible offsets, starting
at zero. Use nonnegative integer counts to implement any rational law.
The receiver knows the requested age but cannot condition its test on
the realized offset. First remove the alternating component algebraically,
then bound the remaining sum of adjacent-date observations.
-/

namespace Seed

variable {V : Type}
theorem sum_append (xs ys : List V) (f : V → Int) :
    S (xs ++ ys) f = S xs f + S ys f := by
  induction xs with
  | nil => simp [S]
  | cons x xs ih => rw [List.cons_append,sum_cons,sum_cons,ih,Int.add_assoc]

theorem sum_copies (x : V) (f : V → Int) (n : Nat) :
    S (List.replicate n x) f = (n : Int)*f x := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [List.replicate_succ,sum_cons,ih,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

theorem swap_totals (xs : List V) (g : Nat → V → Int) (n : Nat) :
    total (fun t => S xs (g t)) n = S xs (fun x => total (fun t => g t x) n) := by
  induction n with
  | zero => simp only [total,sum_const,Int.mul_zero]
  | succ n ih => simp only [total,ih,sum_add]

theorem sum_sq (xs : List V) (g : V → Int) :
    sq (S xs g) ≤ (xs.length : Int)*Q xs g := by
  have h := cs xs (fun _ => 1) g
  simp only [pair,Int.one_mul,Q,show sq 1 = 1 from rfl,sum_const,Int.mul_one] at h
  exact h

/-- A collection of observations, each with its own bound, can be
combined into a bound on the sum without any independence assumption. -/
theorem combine (xs : List V) (g : Nat → V → Int) (n : Nat) (D C : Int)
    (pos : 0 ≤ D) (h : ∀ x ∈ xs, D * total (fun t => sq (g t x)) n ≤ C) :
    D * total (fun t => sq (S xs (g t))) n ≤ sq (xs.length : Int) * C := by
  have b := total_le (n := n) (fun t _ => sum_sq xs (g t))
  rw [total_mul] at b
  unfold Q at b
  rw [swap_totals] at b
  have p := sum_le xs (g := fun _ => C) h
  rw [sum_mul,sum_const] at p
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left b pos)
  rw [Int.mul_left_comm, sq,Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_left p (by omega)

namespace Timing

def alt : List Int → Int
  | [] => 0
  | a :: w => a - alt w

def weighted (z : Nat → Int) (k : Nat) : List Int → Int
  | [] => 0
  | a :: w => a * z k + weighted z (k+1) w

abbrev Atom := Nat × Bool
def signed (b : Bool) (x : Int) := if b then -x else x

def value (z : Nat → Int) (a : Atom) := signed a.2 (z a.1 + z (a.1+1))

/-- Unit copies of the signed coefficients of the quotient by 1+z,
after removing the remainder at z = -1. -/
def atoms (k : Nat) : List Int → List Atom
  | [] => []
  | _ :: w => List.replicate (alt w).natAbs (k,decide (alt w < 0)) ++ atoms (k+1) w

theorem abs_sign (a x : Int) :
    (a.natAbs : Int)*signed (decide (a < 0)) x = a*x := by
  unfold signed
  by_cases h : a < 0
  · simp only [decide_eq_true h,ite_true,show (a.natAbs : Int) = -a by omega,Int.neg_mul_neg]
  · simp [h,show (a.natAbs : Int) = a by omega]

theorem factor (w : List Int) (z : Nat → Int) (k : Nat) :
    weighted z k w = alt w * z k + S (atoms k w) (value z) := by
  induction w generalizing k with
  | nil => simp [weighted,alt,atoms,S]
  | cons a w ih =>
    rw [weighted,ih,atoms,sum_append,sum_copies,alt]
    unfold value
    simp only [abs_sign,Int.sub_mul,Int.mul_add]
    omega

theorem support (w : List Int) (k : Nat) {a : Atom} (ha : a ∈ atoms k w) :
    a.1 < k + w.length := by
  induction w generalizing k with
  | nil => simp [atoms] at ha
  | cons b w ih =>
    rw [atoms,List.mem_append] at ha
    rw [List.length_cons]
    rcases ha with h|h
    · rw [(List.mem_replicate.mp h).2]; simp
    · have e := ih (k+1) h
      omega

def fee (w : List Int) := (atoms 0 w).length

end Timing

namespace Network
open Timing

variable {G : Network V} {J : Flow V} {u : Trace V} {n : Nat}

theorem later (c : G.Carries J (u 0)) (h : G.Runs u n)
    {k : Nat} (hk : k ≤ n) :
    G.reserve (carry J u k) (u k) ≤ G.reserve J (u 0) := by
  have r := full_identity (n := k) c (fun t ht => h t (by omega))
  have p : 0 ≤ total (fun t => Q G.sites (adjacent u t)) k := by
    have z := total_le (n := k) (f := fun _ => 0) (fun t _ => Q_nn G.sites (adjacent u t))
    rw [total_const,Int.mul_zero] at z
    exact z
  have m := Int.mul_nonneg (Int.le_of_lt G.positive) p
  omega

def readAt (G : Network V) (u f : Trace V) (t i : Nat) :=
  pair G.sites (u (t+i)) (f t)

theorem atom_bound (c : G.Carries J (u 0)) {L : Nat} (h : G.Runs u (n+L))
    (f : Trace V) {B : Int} (pos : 0 ≤ B) (b : ∀ t, t < n → Q G.sites (f t) ≤ B)
    (a : Atom) (k : a.1 ≤ L) :
    G.D * total (fun t => sq (value (G.readAt u f t) a)) n ≤ B * G.reserve J (u 0) := by
  let v := fun i => u (i+a.1)
  have tick : G.Runs v n := by
    intro t ht
    unfold v
    rw [show t+1+a.1 = t+a.1+1 by omega]
    exact h _ (by omega)
  have start : G.Carries (carry J u a.1) (v 0) := by
    simpa only [v,Nat.zero_add] using propagated c h (show a.1 ≤ n+L by omega)
  have step := adjacent_budget start tick f pos b
  have eq (t : Nat) :
      sq (value (G.readAt u f t) a) = sq (pair G.sites (adjacent v t) (f t)) := by
    have id (x : Int) : sq (signed a.2 x) = sq x := by
      cases a.2 <;> simp [signed,sq,Int.neg_mul_neg]
    rw [value,id]
    simp only [readAt,adjacent,v,pair,Int.add_mul,sum_add,
      show t+1+a.1 = t+(a.1+1) by omega]
  simp only [eq]
  apply Int.le_trans step
  apply Int.mul_le_mul_of_nonneg_left _ pos
  simp only [v,Nat.zero_add]
  exact later c h (by omega)

/-- Finite, state-space-independent lifetime bound for any balanced
offset law. No lower bound on the chance of a stay is used. -/
theorem jitter (w : List Int) (parity : alt w = 0) (c : G.Carries J (u 0))
    (h : G.Runs u (n+w.length)) (f : Trace V) {B : Int} (pos : 0 ≤ B)
    (b : ∀ t, t < n → Q G.sites (f t) ≤ B) :
    G.D * total (fun t => sq (weighted (G.readAt u f t) 0 w)) n ≤
      sq (fee w : Int) * (B * G.reserve J (u 0)) := by
  simp only [factor, parity, Int.zero_mul, Int.zero_add]
  apply combine _ _ _ _ _ (Int.le_of_lt G.positive)
  intro a ha
  have l := support w 0 ha
  exact atom_bound c h f pos b a (by omega)

end Network
end Seed
