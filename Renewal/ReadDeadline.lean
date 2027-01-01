module

public import ThroughReader

@[expose] public section

/-! # Eight states from a completely wrong start
Index by distance above the least favorable endpoint. Arrivals
agree with the hidden sign with weight nine and disagree with
weight one. An answer fails at levels 0 through 3. Weighting is
independent at every offer. This computes a scalar error target.
-/
namespace ReadDeadline
open ThroughReader

structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat

def atSite (v : Row) : Nat → Nat
  | 0 => v.a
  | 1 => v.b
  | 2 => v.c
  | 3 => v.d
  | 4 => v.e
  | 5 => v.f
  | 6 => v.g
  | _ => v.h

def next (v : Row) : Row :=
  ⟨9*v.b+v.a,9*v.c+v.a,9*v.d+v.b,9*v.e+v.c,
   9*v.f+v.d,9*v.g+v.e,9*v.h+v.f,9*v.h+v.g⟩

def bad : Nat → Row
  | 0 => ⟨1,1,1,1,0,0,0,0⟩
  | n+1 => next (bad n)

def aligned (s : Bool) (i : Nat) := if s then i else 7-i

theorem mirror (s u : Bool) (i : Nat) (bound : i ≤ 7) :
    aligned s (gate 7 (i,u)).1 =
      (gate 7 (aligned s i,u == s)).1 := by
  have x : ∀ a b : Bool, ∀ j : Fin 8, aligned a (gate 7 (j.val,b)).1 =
      (gate 7 (aligned a j.val,b == a)).1 := by decide
  exact x s u ⟨i,by omega⟩

theorem initial (i : Nat) (hi : i ≤ 7) :
    atSite (bad 0) i = if i < 4 then 1 else 0 := by
  have e : ∀ j : Fin 8, atSite (bad 0) j.val = if j.val < 4 then 1 else 0 := by decide
  exact e ⟨i,by omega⟩

theorem branches (v : Row) (i : Nat) (bound : i ≤ 7) :
    atSite (next v) i =
      9 * atSite v (gate 7 (i,true)).1 + atSite v (gate 7 (i,false)).1 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> subst i <;> rfl

def monotone (v : Row) :=
  v.b ≤ v.a ∧ v.c ≤ v.b ∧ v.d ≤ v.c ∧ v.e ≤ v.d ∧
  v.f ≤ v.e ∧ v.g ≤ v.f ∧ v.h ≤ v.g

theorem spatial (n : Nat) : monotone (bad n) := by
  induction n with
  | zero => unfold monotone; decide
  | succ n ih => simp only [bad,monotone,next] at *; omega

theorem worst (n i : Nat) : atSite (bad n) i ≤ (bad n).a := by
  have m := spatial n
  unfold monotone at m
  unfold atSite
  split <;> omega

theorem temporal (n : Nat) : (bad (n+1)).a ≤ 10*(bad n).a := by
  have x := (spatial n).1
  change 9*(bad n).b+(bad n).a ≤ _
  omega

theorem dates :
    154472*10^25 ≤ 10^9*(bad 25).a ∧
    10^9*(bad 26).a < 154472*10^26 := by decide +kernel

theorem thereafter (n : Nat) (h : 26 ≤ n) :
    10^9*(bad n).a < 154472*10^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases t : n = 25
    · subst n; exact dates.2
    have a := ih (by omega)
    have b := Nat.mul_le_mul_left (10^9) (temporal n)
    rw [Nat.pow_succ 10 n,← Nat.mul_assoc]
    omega

theorem all_starts (n : Nat) (h : 26 ≤ n) (i : Nat) (s : Bool) :
    10^9 * atSite (bad n) (aligned s i) < 154472*10^n :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (worst _ _)) (thereafter n h)

theorem too_early (n : Nat) (h : n ≤ 25) :
    154472*10^n ≤ 10^9*(bad n).a := by
  have t : ∀ d k : Nat, k+d=25 → 154472*10^k ≤ 10^9*(bad k).a := by
    intro d
    induction d with
    | zero =>
      intro k e; have : k = 25 := by omega
      subst k; exact dates.1
    | succ d ih =>
      intro k e
      have a := ih (k+1) (by omega)
      have b := Nat.mul_le_mul_left (10^9) (temporal k)
      rw [Nat.pow_succ,← Nat.mul_assoc] at a
      omega
  exact t (25-n) n (by omega)

end ReadDeadline
