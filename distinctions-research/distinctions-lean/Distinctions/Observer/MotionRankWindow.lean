module

public import Distinctions.Observer.MotionRankSharp
public import Distinctions.Observer.MotionRankLocal

@[expose] public section

/-!
# From a spatial count to a finite test

Every fixed finite interval of ranks eventually reveals all its
compulsory ranks under a growing two-sided scan. The scan radius
depends on the streams. This does not give a uniform waiting time
or replace the full plane by a one-sided trajectory.
-/

noncomputable section
namespace Distinctions.Observer.MotionRank
open scoped Classical
open Module Finset

def required (x y : Stream) (k : ℤ) (n : ℕ) :=
  univ.filter (fun i : Fin n => ¬ Exempt x y (k+i.val))

def seen (trade : ℤ → ℤ → Prop) (k : ℤ) (n : ℕ) (t : ℕ) :=
  univ.filter (fun i : Fin n =>
    ∃ j : ℤ, -(t:ℤ) ≤ j ∧ j ≤ t ∧ trade (k+i.val-j) j)

theorem required_card (x y : Stream) (k : ℤ) (n : ℕ) :
    (required x y k n).card = count x y k n := by
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  rw [← card_map (f := e),count_eq]
  congr 1
  ext i
  simp only [required,mem_map,mem_filter,mem_univ,true_and,mem_range]
  constructor
  · rintro ⟨j,h,rfl⟩
    exact ⟨j.isLt,h⟩
  · rintro ⟨h,ht⟩
    exact ⟨⟨i,h⟩,ht,rfl⟩

variable {x y : Stream} {trade : ℤ → ℤ → Prop} {r : Bool}

theorem scan (h : Service x y trade) (hx : Stock x r) (hy : Stock y (!r))
    (k : ℤ) (n : ℕ) :
    ∃ T : ℕ, ∀ t ≥ T, seen trade k n t = required x y k n := by
  have witness (i : Fin n) : ∃ j : ℤ,
      ¬ Exempt x y (k+i.val) → trade (k+i.val-j) j := by
    by_cases hi : Exempt x y (k+i.val)
    · exact ⟨0,fun he => (he hi).elim⟩
    rw [never h hx hy] at hi
    push_neg at hi
    obtain ⟨j,hj⟩ := hi
    exact ⟨j,fun _ => hj⟩
  choose j hj using witness
  refine ⟨∑ i, (j i).natAbs,?_⟩
  intro t ht
  ext i
  simp only [seen,required,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨a,_,_,ha⟩ he
    exact (never h hx hy).mp he a ha
  · intro hi
    have hl := (single_le_sum (f := fun l => (j l).natAbs)
      (s := univ) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ht
    exact ⟨j i,by omega,by omega,hj i hi⟩

theorem prepared (h : Service x y trade) (hx : Stock x r) (hy : Stock y (!r))
    (k : ℤ) (n : ℕ) :
    ∃ T : ℕ, ∀ t ≥ T,
      finrank ℂ (sector (seen trade k n t)) ≤ 4^((n+2)/3) := by
  obtain ⟨T,hT⟩ := scan h hx hy k n
  refine ⟨T,fun t ht => ?_⟩
  rw [hT t ht,dimension,required_card,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) (by have := two_thirds hx y k n; omega)

theorem attained (n : ℕ) :
    ∃ T : ℕ, ∀ t ≥ T,
      finrank ℂ (sector (seen (gate upperThird lowerThird) 0 n t)) = 4^((n+2)/3) := by
  obtain ⟨h,hc⟩ := sharp n
  obtain ⟨T,hT⟩ := scan h stocks.1 stocks.2 0 n
  refine ⟨T,fun t ht => ?_⟩
  rw [hT t ht,dimension,required_card,hc,Fintype.card_fin]
  congr 1
  omega

/-- Delay the lower stream's rare positions by one after a distant
multiple of three. Exactly one gap lengthens from three to four. -/
def delayed (T : ℕ) : Stream := fun i =>
  !upperThird (if i ≤ 3*(T:ℤ)+1 then i else i-1)

theorem admissible (T : ℕ) : Stock (delayed T) false := by
  constructor
  · intro i hi
    simp [delayed,upperThird] at hi ⊢
    split_ifs at * <;> omega
  · intro i
    let j := i + ((3-i)%3)
    have hj : i ≤ j ∧ j ≤ i+2 ∧ j % 3 = 0 := by unfold j; omega
    by_cases h : j ≤ 3*(T:ℤ)+1
    · exact ⟨j,hj.1,by omega,by simp [delayed,h,upperThird,hj.2.2]⟩
    · exact ⟨j+1,by omega,by omega,by
        simp [delayed,show ¬ j+1 ≤ 3*(T:ℤ)+1 by omega,upperThird,hj.2.2]⟩

/-- Even for one rank, any proposed uniform scan radius can fail. -/
theorem no_uniform (T : ℕ) :
    ∃ y : Stream, Service upperThird y (gate upperThird y) ∧
      0 ∈ required upperThird y 0 1 ∧ 0 ∉ seen (gate upperThird y) 0 1 T := by
  let y := delayed T
  have h := admissible T
  refine ⟨y,(operates _ _).mpr ⟨true,stocks.1,h⟩,?_,?_⟩
  · simp only [required,mem_filter,mem_univ,true_and,Fin.val_zero,Nat.cast_zero,add_zero]
    intro he
    apply he (3*(T:ℤ)+3)
    simp [y,delayed,upperThird,show ¬ 3*(T:ℤ)+3 ≤ 3*(T:ℤ)+1 by omega]
    omega
  · simp only [seen,mem_filter,mem_univ,true_and,Fin.val_zero,Nat.cast_zero,add_zero]
    rintro ⟨j,_,hj,ht⟩
    have eq := (decision stocks.1 h _ _).mp ht
    have same : delayed T j = lowerThird j := by
      simp [delayed,lowerThird,show j ≤ 3*(T:ℤ)+1 by omega]
    exact origin j (eq.trans same)

end Distinctions.Observer.MotionRank
