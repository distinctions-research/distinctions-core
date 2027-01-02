module
public import Spacetime.Triangles

/-!
# Recursion C09. The odd path after replacement

The physical signs are Booleans. The generators are the coherent
refusal's support move (exchange ++ and --), and deletion or insertion
of an equal pair at the left end. Right-end deletion will follow.
This is connectivity only. No rates or equilibration are used.
-/
@[expose] public section
namespace PathCharge
abbrev Word := List Bool
def val (b : Bool) : ℤ := if b then 1 else -1
def Q : Word → ℤ
  | [] => 0
  | b :: l => val b - Q l

inductive Reach : Word → Word → Prop
  | refl (x) : Reach x x
  | symm {x y} : Reach x y → Reach y x
  | trans {x y z} : Reach x y → Reach y z → Reach x z
  | change (p : Word) (a b : Bool) (l : Word) :
      Reach (p ++ a :: a :: l) (p ++ b :: b :: l)
  | retire (a : Bool) (l : Word) : Reach (a :: a :: l) l

theorem append (x y : Word) : Q (x ++ y) = Q x + (-1 : ℤ)^x.length * Q y := by
  induction x with
  | nil => simp [Q]
  | cons a x ih => simp only [List.cons_append,Q,ih,List.length_cons,pow_succ]; ring

theorem invariant {x y} (h : Reach x y) : Q x = Q y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | change => simp [append, Q]
  | retire => simp [Q]

/-- Slide a matched pair one step to the left by matching its sign to
the preceding sign. Repeating this realizes internal deletion. -/
theorem remove (p : Word) (a : Bool) (l : Word) : Reach (p ++ a :: a :: l) (p ++ l) := by
  induction p using List.reverseRecOn generalizing a l with
  | nil => exact Reach.retire a l
  | append_singleton p b ih =>
    refine (Reach.change (p ++ [b]) a b l).trans ?_
    simpa using ih b (b :: l)

theorem prefix_bit (b : Bool) {x y} (h : Reach x y) : Reach (b :: x) (b :: y) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | change p a c l => exact Reach.change (b::p) a c l
  | retire a l => exact remove [b] a l

/-- A reduced suffix has sign opposite to the next bit, or is empty. -/
inductive Normal : Word → Prop
  | nil : Normal []
  | cons {b : Bool} {x : Word} : Normal x → val b * Q x ≤ 0 → Normal (b::x)

theorem head {a x} (h : Normal (a::x)) :
    (a = true ∧ 0 < Q (a::x)) ∨ (a = false ∧ Q (a::x) < 0) := by
  cases h with
  | cons _ e => cases a <;> simp [val, Q] at * <;> omega

theorem reduce (x : Word) : ∃ y, Reach x y ∧ Normal y := by
  induction x with
  | nil => exact ⟨[],.refl _,.nil⟩
  | cons b x ih =>
    obtain ⟨y,h,n⟩ := ih
    have r := prefix_bit b h
    cases y with
    | nil => exact ⟨_, r, .cons n (by simp [Q])⟩
    | cons c y =>
      by_cases e : b = c
      · subst c
        exact ⟨y, r.trans (.retire b y), by cases n; assumption⟩
      · refine ⟨_, r, .cons n ?_⟩
        have z := head n
        cases b <;> cases c <;> simp [val] at * <;> omega

theorem unique {x y} (h : Normal x) (k : Normal y) (e : Q x = Q y) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y => have u := head k; rw [show Q [] = 0 by rfl] at e; omega
  | cons a x ih =>
    have u := head h
    cases y with
    | nil => rw [show Q [] = 0 by rfl] at e; omega
    | cons b y =>
      have v := head k
      have ab : a = b := by rcases u with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
                              rcases v with ⟨rfl,_⟩|⟨rfl,_⟩ <;> first | rfl | omega
      subst b
      simp only [Q, sub_right_inj] at e
      exact congrArg (List.cons a) (ih (by cases h; assumption) (by cases k; assumption) e)

theorem complete (x y : Word) : Reach x y ↔ Q x = Q y := by
  refine ⟨invariant, fun e => ?_⟩
  obtain ⟨u,h,n⟩ := reduce x
  obtain ⟨v,k,m⟩ := reduce y
  have t := unique n m ((invariant h).symm.trans (e.trans (invariant k)))
  subst v
  exact h.trans k.symm

theorem reverse (x : Word) : Q x.reverse = -((-1 : ℤ)^x.length) * Q x := by
  induction x with
  | nil => simp [Q]
  | cons a x ih =>
    rw [List.reverse_cons, append, ih, List.length_reverse, List.length_cons, pow_succ]
    simp only [Q]; ring

theorem odd_reverse (x : Word) (h : Odd x.length) : Q x.reverse = Q x := by
  rw [reverse, h.neg_one_pow]; ring

theorem split (x y : Word) (b : Bool) (h : Odd x.length) :
    Q x + Q y = Q (x ++ b :: y) + val b := by
  rw [append, h.neg_one_pow, Q]; ring

theorem even_failure : Q [true,false] ≠ Q [true,false].reverse := by decide

def Alternating : Word → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a ≠ b ∧ Alternating (b :: l)

theorem alternating (x : Word) : Normal x ↔ Alternating x := by
  induction x with
  | nil => exact ⟨fun _ => trivial, fun _ => .nil⟩
  | cons a l ih =>
    cases l with
    | nil => exact ⟨fun _ => trivial, fun _ => .cons .nil (by simp [Q])⟩
    | cons b l =>
      rw [Alternating, ← ih]
      constructor
      · intro h
        cases h with
        | cons n e =>
          refine ⟨?_, n⟩
          have s := head n
          intro eq
          subst b
          cases a <;> simp [val] at * <;> omega
      · rintro ⟨ne,n⟩
        refine .cons n ?_
        have s := head n
        cases a <;> cases b <;> simp [val] at * <;> omega

open Finset

/-- In staggered coordinates, after cutting the old center, a history
is specified by the position of the inserted sign. Deleting that
position must leave sum one. The old center itself is not counted. -/
def histories {I : Type} [Fintype I] [DecidableEq I] (x : I → Bool) (b : Bool) :=
  univ.filter fun j => x j = b ∧ ∑ i ∈ univ.erase j, val (x i) = 1

theorem count_histories {I : Type} [Fintype I] [DecidableEq I] (x : I → Bool)
    (b : Bool) (l : ℕ) (size : Fintype.card I = 2*l)
    (sum : ∑ i, val (x i) = 1 + val b) :
    (histories x b).card = l + (if b then 1 else 0) := by
  have eq : histories x b = univ.filter fun j => x j = b := by
    ext j
    simp only [histories, mem_filter, mem_univ, true_and]
    refine ⟨And.left, fun e => ⟨e, ?_⟩⟩
    have h := sum_erase_add _ (fun i => val (x i)) (mem_univ j)
    rw [sum, e] at h
    omega
  rw [eq]
  have calcSum : (∑ i, val (x i)) * val b =
      2 * ((univ.filter fun i => x i = b).card : ℤ) - Fintype.card I := by
    have term (i : I) : val (x i) * val b = 2 * (if x i = b then (1:ℤ) else 0) - 1 := by
      cases b <;> cases x i <;> decide
    rw [sum_mul]
    simp_rw [term]
    rw [sum_sub_distrib, ← mul_sum, sum_boole]
    simp
  rw [sum, size] at calcSum
  cases b <;> simp [val] at calcSum ⊢ <;> omega

end PathCharge
