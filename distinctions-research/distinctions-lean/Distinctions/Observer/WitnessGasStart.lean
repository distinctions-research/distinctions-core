module

public import Distinctions.Observer.WitnessGasCount

@[expose] public section

/-!
# Two independent endpoint tests constrain successful preparation

The proof works in a finite uniform sample space. Neither the local
source nor the distribution of marks is inferred from the record rule.
The independence and reflection conditions are stated just for the
events concerned. Failing samples are kept in every denominator.
-/
namespace Distinctions.Observer.WitnessGas.Echo.Line.Count

open Finset

theorem parity (d : World) (n : Nat) (f g : Slice) (x : Int)
    (h : ∀ y : Int, (y+n)%2 = x%2 → f y = g y) :
    rewind d n f x = rewind d n g x := by
  induction n generalizing f g with
  | zero => exact h x (by omega)
  | succ n ih =>
    apply ih (retreat (d n) f) (retreat (d n) g)
    intro y e
    simp only [retreat,flight,h (y-1) (by omega),h (y+1) (by omega)]

theorem at_site (d : World) (a x : Int) (p q : Bool) :
    prepare d (plan d a p q) x = prepare d (answer d (shade a p q x)) x := by
  apply parity d 4
  intro y e
  have r (t : Nat) (i : Int) (h : (i+t)%2 = x%2) :
      plan d a p q t i = answer d (shade a p q x) t i := by
    unfold plan shade
    rw [show (i+↑t-a)%2 = (x-a)%2 by omega]
  rw [r 3 (y-1) (by omega), r 3 (y+1) (by omega), r 2 y (by omega)]

variable {Ω : Type} [Fintype Ω]

def FitsAt (d : Ω → World) (v : Ω → History) (x : Int) (p : Bool) (ω : Ω) : Prop :=
  v ω 0 x = prepare (d ω) (answer (d ω) p) x

def Symmetric (P : Bool → Ω → Prop) : Prop :=
  ways (P true) = ways (P false) ∧
    ways (fun ω => P true ω ∧ P false ω) * 64 ≤ Fintype.card Ω

def Separate (P Q : Bool → Ω → Prop) : Prop :=
  ∀ p, ways (fun ω => P p ω ∧ Q p ω)*Fintype.card Ω ≤ ways (P p)*ways (Q p)

open scoped Classical in
theorem as_filter (P : Ω → Prop) : ways P = (univ.filter P).card := by
  rw [same_count, Fintype.card_subtype]

theorem addition (P Q : Ω → Prop) :
    ways P + ways Q ≤ Fintype.card Ω + ways (fun ω => P ω ∧ Q ω) := by
  classical
  rw [as_filter, as_filter, ← Finset.card_union_add_card_inter, as_filter]
  apply Nat.add_le_add (Finset.card_le_univ _)
  apply Finset.card_le_card
  intro i hi
  simpa only [mem_inter, mem_filter, mem_univ, true_and] using hi

theorem one_end {P : Bool → Ω → Prop} (symm : Symmetric P) (p : Bool) :
    ways (P p)*128 ≤ 65*Fintype.card Ω := by
  have e := addition (P true) (P false)
  obtain ⟨a,b⟩ := symm
  cases p <;> omega

theorem both_ends [Nonempty Ω] {P Q : Bool → Ω → Prop}
    (l : Symmetric P) (r : Symmetric Q) (sep : Separate P Q) (p : Bool) :
    ways (fun ω => P p ω ∧ Q p ω)*16384 ≤ 4225*Fintype.card Ω := by
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Ω))
  have h := Nat.mul_le_mul (one_end l p) (one_end r p)
  have le := Nat.mul_le_mul_right (128*128) (sep p)
  refine le_trans (le_of_eq ?_) (le_trans le (le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))))
  · change _ * (128*128) * _ = _
    ac_rfl
  · ac_rfl
  · change _ = 65*65*_*_
    ac_rfl

theorem envelope (n : Nat) (hn : 11 ≤ n) :
    (2^(n-9)+13)*(26*n+73)*1000 ≤ 2*4^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have a : 2^(n+1-9)+13 ≤ 2*(2^(n-9)+13) := by
      rw [show n+1-9 = n-9+1 by omega, Nat.pow_succ]; omega
    have b : 26*(n+1)+73 ≤ 2*(26*n+73) := by omega
    apply le_trans (Nat.mul_le_mul_right 1000 (Nat.mul_le_mul a b))
    rw [Nat.pow_succ]
    refine le_trans (le_of_eq ?_) (le_trans (Nat.mul_le_mul_right (2*2) ih) (le_of_eq ?_))
    · ac_rfl
    · rw [Nat.mul_assoc]

theorem rare {M n k mixed N : Nat} (hn : 11 ≤ n) (width : M ≤ 2^(n-9)+13)
    (wave_cost : 16*k*4^(2*n-3) = N)
    (mix_cost : mixed*4^n ≤ (26*n+72)*N) :
    M*(mixed + 16*k)*1000 ≤ 2*N := by
  have q : 16*k*4^n ≤ N := by
    rw [← wave_cost]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have e : (mixed + 16*k)*4^n ≤ (26*n+73)*N := by
    rw [Nat.add_mul, show 26*n+73 = (26*n+72)+1 by omega, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add mix_cost q
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^n from Nat.pow_pos (by decide))
  have le := Nat.mul_le_mul_right 1000 (Nat.mul_le_mul width e)
  refine le_trans (le_of_eq ?_) (le_trans le (le_trans (le_of_eq ?_)
    (le_trans (Nat.mul_le_mul_right N (envelope n hn)) (le_of_eq ?_))))
  · ac_rfl
  · ac_rfl
  · ac_rfl

variable {d : Ω → World} {v : Ω → History} {a b x y : Int} {n k : Nat}

theorem formation [Nonempty Ω] {M mixed : Nat} (hn : 11 ≤ n)
    (len : b+1 = a+M) (width : M ≤ 2^(n-9)+13)
    (lo : a+5 ≤ x) (hi : y+5 ≤ b) (order : x ≤ y) (even : x%2 = y%2)
    (marks : ∀ ω t i, WaveAt (d ω) t i) (run : ∀ ω, Runs (d ω) (v ω))
    (left : Symmetric (FitsAt d v x)) (right : Symmetric (FitsAt d v y))
    (apart : Separate (FitsAt d v x) (FitsAt d v y))
    (names : ∀ i, Names d i n k)
    (lift_bound : ∀ i, ways (fun ω => ¬ UniformSide n (observed (d ω) i)) ≤ mixed)
    (wave_cost : 16*k*4^(2*n-3) = Fintype.card Ω)
    (mix_cost : mixed*4^n ≤ (26*n+72)*Fintype.card Ω) :
    ways (fun ω => Tested (d ω) (v ω) a b n)*100 < 52*Fintype.card Ω := by
  let bad (i : Int) (ω : Ω) :=
    ¬ UniformSide n (observed (d ω) i) ∨ ¬ Overlap (d ω) i n
  have h : ∀ i, ways (bad i) ≤ mixed + 16*k := fun i =>
    (union _ _).trans (Nat.add_le_add (lift_bound i) (overlap_bound (by omega) marks (names i)))
  let fail (ω : Ω) := ∃ i, a ≤ i ∧ i < a+M ∧ bad i ω
  let hit (p : Bool) (ω : Ω) := FitsAt d v x p ω ∧ FitsAt d v y p ω
  have total : ways fail * 1000 ≤ 2*Fintype.card Ω :=
    (Nat.mul_le_mul_right _ (interval bad a M _ h)).trans (rare hn width wave_cost mix_cost)
  have sameAt : ways (fun ω => Tested (d ω) (v ω) a b n) ≤
      ways fail + (ways (hit true) + ways (hit false)) := by
    refine le_trans (mono ?_) ((union _ _).trans (Nat.add_le_add_left (union _ _) _))
    intro ω pass
    apply or_iff_not_imp_left.mpr
    intro clean
    have ok : Regular (d ω) a b n := by
      refine ⟨marks ω, ?_, ?_⟩
      · intro i l r
        exact Classical.byContradiction fun e => clean ⟨i,l,by omega,.inl e⟩
      · intro i l r
        exact Classical.byContradiction fun e => clean ⟨i,l,by omega,.inr e⟩
    obtain ⟨p,q,g⟩ := four_preparations (by omega) (by omega) ok (run ω) pass
    have l := g x lo (by omega)
    have r := g y (by omega) hi
    rw [at_site] at l r
    have e : shade a p q y = shade a p q x := by
      unfold shade; rw [show (y-a)%2 = (x-a)%2 by omega]
    rw [e] at r
    have u : hit (shade a p q x) ω := ⟨l,r⟩
    cases v : shade a p q x
    · exact .inr (v ▸ u)
    · exact .inl (v ▸ u)
  have yes : ways (hit true)*16384 ≤ 4225*Fintype.card Ω := both_ends left right apart true
  have no : ways (hit false)*16384 ≤ 4225*Fintype.card Ω := both_ends left right apart false
  have := Fintype.card_pos (α := Ω)
  omega

end Distinctions.Observer.WitnessGas.Echo.Line.Count
