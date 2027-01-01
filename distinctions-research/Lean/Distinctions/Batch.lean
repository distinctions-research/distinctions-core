module

public import Std

@[expose] public section
/-! # Attainment, overhead and mixtures
The Last Bit, §§13–16, 18–19. The constructions of the matrices are separate
from the arithmetic of a price. No broadcast converse is assumed silently. -/
namespace Distinctions.Batch

def Closed (S : Nat → Prop) : Prop :=
  S 0 ∧ ∀ m n, S m → S n → S (m+n)

def Subadditive (B : Nat → Nat) : Prop :=
  ∀ m n, B (m+n) ≤ B m + B n

def Exact (B : Nat → Nat) (rate n : Nat) : Prop := B n = rate*n

theorem attainable_closed (B : Nat → Nat) (N : Nat) (base : B 0 = 0)
    (sub : Subadditive B) (lower : ∀ n, N*n ≤ B n) :
    Closed (Exact B N) := by
  refine ⟨by simp [Exact,base], ?_⟩
  intro m n hm hn
  unfold Exact at *
  have h := sub m n
  rw [hm,hn, ← Nat.mul_add] at h
  exact Nat.le_antisymm h (lower _)

def price (S : Nat → Prop) [DecidablePred S] (rate n : Nat) : Nat :=
  rate*n + if S n then 0 else 1

theorem exact_iff (S : Nat → Prop) [DecidablePred S] (rate n : Nat) :
    Exact (price S rate) rate n ↔ S n := by
  by_cases h : S n <;> simp [Exact,price,h]

theorem gap_subadditive_iff (S : Nat → Prop) [DecidablePred S] (N : Nat) :
    Subadditive (price S N) ↔ ∀ m n, S m → S n → S (m+n) := by
  constructor
  · intro sub m n hm hn
    have b := sub m n
    apply Classical.byContradiction
    intro h
    simp only [price,Nat.mul_add, ite_eq_left hm, ite_eq_left hn, ite_eq_right h] at b
    omega
  · intro cl m n
    simp only [price,Nat.mul_add]
    split <;> split <;> split <;> first | omega | (exfalso; apply ‹¬S (m+n)›; exact cl _ _ (by assumption) (by assumption))

theorem price_formula (B : Nat → Nat) (S : Nat → Prop) [DecidablePred S] (N : Nat)
    (lo : ∀ n, N*n ≤ B n) (hi : ∀ n, B n ≤ N*n+1)
    (test : ∀ n, Exact B N n ↔ S n) : B = price S N := by
  funext n
  have l := lo n
  have u := hi n
  unfold price
  split
  · rename_i h
    exact (test n).mpr h
  · rename_i h
    have ne := mt (test n).mp h
    unfold Exact at ne
    omega

/-- An integer form of the epsilon guarantee, valid at every n > k. -/
theorem rate_modulus (B : Nat → Nat) (N : Nat) (hi : ∀ n, B n ≤ N*n+1)
    (k n : Nat) (h : k < n) : k*B n < k*(N*n)+n := by
  have lt := Nat.mul_le_mul_left k (hi n)
  rw [Nat.mul_add,Nat.mul_one] at lt
  omega

theorem three_five (n : Nat) :
    (∃ a b : Nat, n = 3*a+5*b) ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4 ∧ n ≠ 7 := by
  constructor
  · rintro ⟨a,b,h⟩
    omega
  · intro h
    by_cases h0 : n%3 = 0
    · exact ⟨n/3,0,by omega⟩
    by_cases h1 : n%3 = 1
    · exact ⟨(n-10)/3,2,by omega⟩
    exact ⟨(n-5)/3,1,by omega⟩

/-- Any positive element of an additive set is an eventual period.
We use a finite induction over residue classes, not a finiteness axiom. -/
theorem eventual_period (S : Nat → Prop) (cl : Closed S) (p : Nat)
    (pos : 0 < p) (hp : S p) : ∃ N, ∀ n ≥ N, S (n+p) ↔ S n := by
  have advance (n k : Nat) (hn : S n) : S (n+p*k) := by
    induction k with
    | zero => simpa using hn
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc]; exact cl.2 _ _ ih hp
  have bound (r : Nat) : ∃ N, ∀ n ≥ N, n%p < r → S (n+p) → S n := by
    induction r with
    | zero => exact ⟨0,by intros;omega⟩
    | succ r ih =>
      obtain ⟨N,b⟩ := ih
      by_cases ex : ∃ x, S x ∧ x%p = r
      · obtain ⟨x,hx,rx⟩ := ex
        refine ⟨max x N, ?_⟩
        intro n large rem next
        by_cases h : n%p < r
        · exact b n (by omega) h next
        have hxn : x/p ≤ n/p := Nat.div_le_div_right (by omega)
        have rep : n = x+p*(n/p-x/p) := by
          rw [Nat.mul_sub]
          have ax := Nat.mod_add_div x p
          have an := Nat.mod_add_div n p
          omega
        exact rep.symm ▸ advance x (n/p-x/p) hx
      · refine ⟨N, ?_⟩
        intro n large rem next
        apply b n large _ next
        apply Classical.byContradiction
        intro h
        apply ex
        exact ⟨n+p,next, by rw [Nat.add_mod_right]; omega⟩
  obtain ⟨N,b⟩ := bound p
  exact ⟨N,fun n h => ⟨b n h (Nat.mod_lt n pos), fun hn => cl.2 _ _ hn hp⟩⟩

def mixed (p q : Nat) : Prop := (p = 0 ∧ q = 0) ∨ (0 < p ∧ 0 < q)

theorem mixed_closed {p q r s : Nat} (a : mixed p q) (b : mixed r s) :
    mixed (p+r) (q+s) := by unfold mixed at *;omega

theorem indecomposable {p q r s : Nat} (a : mixed p q) (b : mixed r s)
    (one : q+s=1) : (p=0 ∧ q=0) ∨ (r=0 ∧ s=0) := by unfold mixed at *;omega

inductive Generated (K : Nat) : Nat → Nat → Prop where
  | gen {p q} : p ≤ K → mixed p q → Generated K p q
  | add {p q r s} : Generated K p q → Generated K r s → Generated K (p+r) (q+s)

/-- No finite family of attainable mixtures can generate all attainable mixtures.
It suffices to bound the first coordinate of each proposed generator. -/
theorem missing_generator (K : Nat) :
    mixed (K+1) 1 ∧ ¬ Generated K (K+1) 1 := by
  have aux (p q : Nat) (h : Generated K p q) : mixed p q ∧ (q=1 → p≤K) := by
    induction h with
    | gen l x => exact ⟨x,fun _ => l⟩
    | add a b ih jh =>
      refine ⟨mixed_closed ih.1 jh.1,?_⟩
      intro one
      have cases := indecomposable ih.1 jh.1 one
      omega
  exact ⟨Or.inr ⟨by omega, by omega⟩,fun h => by have := (aux _ _ h).2 rfl;omega⟩

end Distinctions.Batch
