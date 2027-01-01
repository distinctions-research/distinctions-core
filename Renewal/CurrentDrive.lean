module

public import Flux

@[expose] public section

/-!
# Sign of the current without entropy or a decomposition into cycles

For each labeled pair of reverse events retain only its excess, oriented
in the direction of greater stationary traffic. Clear denominators and
make one copy per unit of excess. Vertex balance says that the lists of
starts and ends are permutations. Products then cancel all stationary
weights. The rate ratio on a call is q^(forward-backward).

Two applications are a common input bias in the delayed repair model
and two separately driven operations with ΔD = 2P - F. The latter
identity and the physical loop in the Common World ring are premises.
-/

namespace CurrentDrive
open Seed

/-- At the negative end of an offered edge (false), a fresh parity
(false) moves to the positive end, leaving a spent parity. -/
def gate (endpoint spent : Bool) := (!spent,!endpoint)

theorem reversible (v u : Bool) :
    gate (gate v u).1 (gate v u).2 = (v,u) ∧
    (gate v u).2.toNat + v.toNat = (gate v u).1.toNat + u.toNat := by
  decide +revert

theorem crossed (v u : Bool) :
    (gate v u).1 ≠ v ↔ v = u := by decide +revert

variable {V : Type}

structure Edge (V : Type) where
  src : V
  dst : V
  forward : Nat
  backward : Nat

def cost (e : Edge V) := (e.forward : Int) - e.backward

def balanced (xs : List (Edge V)) :=
  (xs.map Edge.src).Perm (xs.map Edge.dst)

def prod (w : V → Nat) : List V → Nat
  | [] => 1
  | i::is => w i * prod w is

theorem cancel {xs ys : List V} (h : xs.Perm ys) (w : V → Nat) :
    prod w xs = prod w ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [prod,ih]
  | swap a b xs => simp only [prod]; ac_rfl
  | trans _ _ ih ik => exact ih.trans ik

def times (q : Nat) (w : V → Nat) (src : Edge V → V) (k : Edge V → Nat)
    (xs : List (Edge V)) :=
  prod w (xs.map src) * q ^ (xs.map k).sum

theorem expand (q : Nat) (w : V → Nat) (s : Edge V → V) (k : Edge V → Nat)
    (e : Edge V) (es : List (Edge V)) :
    times q w s k (e::es) = (w (s e) * q^k e) * times q w s k es := by
  simp only [times,List.map_cons,List.sum_cons,prod,Nat.pow_add]; ac_rfl

theorem total_cost (xs : List (Edge V)) :
    S xs cost = ((xs.map Edge.forward).sum : Nat) - ((xs.map Edge.backward).sum : Int) := by
  induction xs with
  | nil => simp [S]
  | cons e es ih =>
    rw [sum_cons,ih]
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,cost]; omega

theorem positive {q : Nat} (hq : 0 < q) (w : V → Nat)
    (xs : List (Edge V)) (nonempty : xs ≠ []) (bal : balanced xs)
    (more : ∀ e ∈ xs, w e.dst * q^e.backward < w e.src * q^e.forward) :
    0 < S xs cost := by
  have aux : ∀ es : List (Edge V), es ≠ [] →
      (∀ e ∈ es, w e.dst * q^e.backward < w e.src * q^e.forward) →
      times q w Edge.dst Edge.backward es < times q w Edge.src Edge.forward es := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
      intro _ h
      rw [expand,expand]
      have a := h e List.mem_cons_self
      by_cases n : es = []
      · subst es; simpa [times,prod] using a
      have b := ih n fun x hx => h x (List.mem_cons_of_mem _ hx)
      exact Nat.mul_lt_mul_of_lt_of_le a (Nat.le_of_lt b) (by omega)
  have lt := aux xs nonempty more
  unfold times at lt
  rw [cancel bal w] at lt
  have less := Nat.lt_of_mul_lt_mul_left lt
  rw [total_cost]
  by_cases e : (xs.map Edge.forward).sum ≤ (xs.map Edge.backward).sum
  · exact False.elim ((Nat.not_lt_of_ge (Nat.pow_le_pow_right hq e)) less)
  · omega

/-- A balanced witness with nonzero exponent rules out exact balance
on all its edges, assuming positive stationary mass on its vertices. -/
theorem witness {q : Nat} (hq : 1 < q) (w : V → Nat)
    (xs : List (Edge V)) (bal : balanced xs)
    (support : 0 < prod w (xs.map Edge.src))
    (nonzero : S xs cost ≠ 0) :
    ¬ ∀ e ∈ xs, w e.dst * q^e.backward = w e.src * q^e.forward := by
  intro same
  have aux : times q w Edge.dst Edge.backward xs = times q w Edge.src Edge.forward xs := by
    clear bal support nonzero
    induction xs with
    | nil => rfl
    | cons e es ih =>
      rw [expand,expand,same e List.mem_cons_self,ih (fun x hx => same x (List.mem_cons_of_mem _ hx))]
  unfold times at aux
  rw [← cancel bal w] at aux
  have eq := Nat.eq_of_mul_eq_mul_left support aux
  have strict : ∀ a b : Nat, a < b → q^a < q^b := by
    intro a b lt
    have l : q^a < q^(a+1) := by
      rw [Nat.pow_succ]
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hq (Nat.pow_pos (n := a) (show 0 < q by omega))
    exact Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by omega) lt)
  rw [total_cost] at nonzero
  rcases Nat.lt_trichotomy (xs.map Edge.backward).sum (xs.map Edge.forward).sum with h|h|h
  · exact Nat.ne_of_lt (strict _ _ h) eq
  · omega
  · exact Nat.ne_of_lt (strict _ _ h) eq.symm

theorem gradient (d : V → Int) (xs : List (Edge V)) (bal : balanced xs) :
    S xs (fun e => d e.dst - d e.src) = 0 := by
  have equal : ∀ a b : List V, a.Perm b → S a d = S b d := by
    intro a b p
    induction p with
    | nil => rfl
    | cons x _ ih => rw [sum_cons,sum_cons,ih]
    | swap a b xs => simp only [sum_cons]; omega
    | trans _ _ ih ik => exact ih.trans ik
  have h := equal _ _ bal
  rw [sum_sub]
  simp only [S,List.map_map,Function.comp_def] at h ⊢
  omega

theorem on_list {A : Type} (xs : List A) {f g : A → Int} (h : ∀ e ∈ xs, f e = g e) :
    S xs f = S xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sum_cons,sum_cons,h x List.mem_cons_self,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem repair_sign (xs : List (Edge V)) (bal : balanced xs)
    (b : V → Int) (j : Edge V → Int)
    (stock : ∀ e ∈ xs, j e = cost e + (b e.dst-b e.src))
    (drive : 0 < S xs cost) : 0 < S xs j := by
  rw [on_list xs (f := j) (g := fun e => cost e + (b e.dst-b e.src)) stock,sum_add,gradient b xs bal]
  omega

/-- Coupling to two drives with integer log odds u and v in a common base. -/
theorem coupled (xs : List (Edge V)) (bal : balanced xs)
    (D : V → Int) (P F : Edge V → Int) (u v : Int)
    (record : ∀ e ∈ xs, D e.dst-D e.src = 2*P e-F e)
    (weights : ∀ e ∈ xs, cost e = u*P e + v*F e) :
    S xs F = 2*S xs P ∧ S xs cost = (u+2*v)*S xs P := by
  have h := gradient D xs bal
  rw [on_list xs (f := fun e => D e.dst - D e.src) (g := fun e => 2*P e-F e) record,sum_sub,sum_mul] at h
  have f : S xs F = 2*S xs P := by omega
  refine ⟨f,?_⟩
  rw [on_list xs (f := cost) (g := fun e => u*P e + v*F e) weights,sum_add,sum_mul,sum_mul,f,Int.add_mul]
  congr 1
  ac_rfl

end CurrentDrive
