module

public import Distinctions.Observer.EncounterCycleWitness
public import Distinctions.Observer.EncounterCycleBounds

@[expose] public section

/-!
# Recombining independent spin labels

A pair of phases with total exponent 0, 1, 2, 3 modulo four has
respectively wrong-order probability 1, 1/2, 0, 1/2 on distinct
letters. Work with twice the number of wrong orders to avoid
division. The phase response table is the input to this calculation.
-/

namespace Distinctions.Observer.EncounterCycle
open Finset

def wrong (i j : ℕ) :=
  if (i+j)%4=0 then 2 else if (i+j)%4=2 then 0 else 1

def oneBody5 (n : ℕ) (w : ℕ → ℕ) := mass n fun r =>
  (five (copies n r) (ready n r)).motion.count 5 w

def oneBody6 (n : ℕ) (w : ℕ → ℕ) := mass n fun r =>
  (six (copies n r) (ready n r)).motion.count 6 w

def doubleErrors (p : (ℕ → ℕ) → ℕ) := p fun i => p (wrong i)

theorem five_response {n : ℕ} (hn : 4 ≤ n) (w : ℕ → ℕ) (h : w 5 = w 1) :
    oneBody5 n w = (2^n - badFive n)*w 1 + badFive n*w 0 ∧ badFive n ≤ 2^n := by
  let g := fun r => let p := five (copies n r) (ready n r); 5*p.blocks+p.fixed
  have ht : mass n g + badFive n = 2^n := by
    rw [←total,badFive,mass,mass,mass,←sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    rw [←mul_add]
    have h1 := at_most_half hn (r := r) (by rw [mem_range] at hr; omega)
    exact congrArg (_ * ·) (five_counts (show ready n r ≤ copies n r by omega)).1
  refine ⟨?_,by omega⟩
  rw [show 2^n-badFive n=mass n g by omega]
  unfold oneBody5 badFive mass
  rw [sum_mul,sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  dsimp only [g]
  rw [Five.distribution,h]
  ring

theorem six_response {n : ℕ} (hn : 4 ≤ n) (w : ℕ → ℕ) (h : w 5 = w 1) :
    oneBody6 n w = (2^n - badSix n)*w 1 + flipped n*w 3 + (badSix n-flipped n)*w 0 ∧
      flipped n ≤ badSix n ∧ badSix n ≤ 2^n := by
  let p := fun r => six (copies n r) (ready n r)
  let g := mass n fun r => (p r).good
  let z := mass n fun r => (p r).idle
  have ht : g + badSix n = 2^n := by
    unfold g badSix
    rw [←total,mass,mass,mass,←sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    rw [←mul_add]
    have h1 := at_most_half hn (r := r) (by rw [mem_range] at hr; omega)
    exact congrArg (_ * ·) (six_counts h1).1
  have hz : flipped n + z = badSix n := by
    unfold flipped z badSix mass
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro r _
    rw [←mul_add]
    rfl
  refine ⟨?_,by omega,by omega⟩
  rw [show 2^n-badSix n=g by omega,show badSix n-flipped n=z by omega]
  unfold oneBody6 g z flipped mass
  rw [sum_mul,sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  dsimp only [p,Six.good]
  rw [Six.distribution,h]
  ring

variable {n : ℕ}

theorem order_five (hn : 4 ≤ n) :
    doubleErrors (oneBody5 n) = 2 * 2^n * badFive n := by
  have w (i : ℕ) : wrong 5 i = wrong 1 i := by
    unfold wrong
    rw [show (5+i)%4=(1+i)%4 by omega]
  have a (i : ℕ) : wrong i 5 = wrong i 1 := by
    unfold wrong
    rw [show (i+5)%4=(i+1)%4 by omega]
  unfold doubleErrors
  rw [(five_response hn _ (congrArg (oneBody5 n) (funext w))).1,
    (five_response hn _ (a 1)).1,(five_response hn _ (a 0)).1]
  have le := (five_response hn _ (a 0)).2
  generalize 2^n = d at *
  generalize badFive n = b at *
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
  rw [hk,Nat.add_sub_cancel_left]
  norm_num [wrong]
  ring

theorem order_six (hn : 4 ≤ n) :
    doubleErrors (oneBody6 n) + 4 * badSix n * flipped n =
      2 * 2^n * (badSix n + flipped n) := by
  have w (i : ℕ) : wrong 5 i = wrong 1 i := by
    unfold wrong
    rw [show (5+i)%4=(1+i)%4 by omega]
  have a (i : ℕ) : wrong i 5 = wrong i 1 := by
    unfold wrong
    rw [show (i+5)%4=(i+1)%4 by omega]
  unfold doubleErrors
  rw [(six_response hn _ (congrArg (oneBody6 n) (funext w))).1,
    (six_response hn _ (a 1)).1,(six_response hn _ (a 3)).1,(six_response hn _ (a 0)).1]
  obtain ⟨le,hi⟩ := (six_response hn _ (a 0)).2
  generalize 2^n = d at *
  generalize badSix n = b at *
  generalize flipped n = r at *
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le le
  rw [hk,Nat.add_sub_cancel_left,hl,Nat.add_sub_cancel_left]
  norm_num [wrong]
  ring

end Distinctions.Observer.EncounterCycle
