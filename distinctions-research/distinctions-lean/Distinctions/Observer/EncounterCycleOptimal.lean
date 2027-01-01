module

public import Distinctions.Observer.EncounterCycleWitness

@[expose] public section

/-!
# A converse for arbitrary copy permutations with label return

At five visits a successful label either stays enabled throughout
or hits exactly once. Each orbit of the latter type accounts for
one initial success and four initial failures. We count these labels
without choosing representatives for the orbits.
-/

namespace Distinctions.Observer.EncounterCycle.Track

variable {X : Type} (p : Track X)

theorem ceiling (n : ℕ) (x : X) : p.hits n x ≤ n := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [hits]
    have := ih (p.next x)
    cases p.on x <;> simp <;> omega

theorem advance (n : ℕ) (x : X) :
    p.hits n (p.next x) + (p.on x).toNat =
      p.hits n x + (p.on (p.next^[n] x)).toNat := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [hits,hits,Function.iterate_succ_apply]
    have := ih (p.next x)
    omega

theorem unchanged {n : ℕ} (h : p.returns n) (x : X) :
    p.hits n (p.next x) = p.hits n x := by
  have e := p.advance n x
  rw [h] at e
  exact Nat.add_right_cancel e

variable [Fintype X]

theorem weight (perm : Function.Bijective p.next)
    (g : X → ℕ) (hg : ∀ x, g (p.next x) = g x) (n : ℕ) :
    (∑ x, g x * p.hits n x) = n * ∑ x, g x * (p.on x).toNat := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    have e := Equiv.sum_comp (Equiv.ofBijective p.next perm)
      (fun x => g x * p.hits n x)
    change (∑ x, g (p.next x) * p.hits n (p.next x)) = _ at e
    simp only [hg] at e
    simp only [hits,Nat.mul_add,Finset.sum_add_distrib,e,ih,Nat.succ_mul,Nat.add_comm]

def once (k : ℕ) := if k = 1 then 1 else 0

theorem winding (h : p.returns 5) :
    ∃ d : ℕ, p.count 5 once = 5*d ∧
      p.count 5 (full 5) + d ≤ p.count 1 id ∧
      p.count 1 id + 4*d ≤ Fintype.card X ∧
      p.count 5 miss + p.count 5 (full 5) + 5*d = Fintype.card X := by
  let g := fun x => once (p.hits 5 x)
  let d := ∑ x, g x * (p.on x).toNat
  have e : p.count 5 once = 5*d := by
    have a := p.weight (p.permutation (v := 4) h) g
      (fun x => congrArg once (p.unchanged h x)) 5
    refine Eq.trans ?_ a
    apply Finset.sum_congr rfl
    intro x _
    simp only [g,once]
    split <;> simp_all only [one_mul,zero_mul]
  refine ⟨d,e,?_,?_,?_⟩
  · unfold d count
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have a : p.hits 5 x = (p.on x).toNat + p.hits 4 (p.next x) := rfl
    have b := p.ceiling 4 (p.next x)
    change full 5 (p.hits 5 x) + g x * (p.on x).toNat ≤ (p.on x).toNat + 0
    unfold g once full
    split <;> split <;> simp only [zero_mul,one_mul] <;> omega
  · have he : p.count 1 id + p.count 5 once ≤ Fintype.card X + d := by
      have card : Fintype.card X = ∑ _ : X, (1:ℕ) := by simp
      rw [card]
      unfold d count
      rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      change (p.on x).toNat + 0 + g x ≤ 1 + g x * (p.on x).toNat
      unfold g once
      cases p.on x <;> split <;> decide
    omega
  · rw [←e,show Fintype.card X = ∑ _ : X, (1:ℕ) by simp]
    unfold count
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have test : ∀ k : Fin 6, miss k.val + full 5 k.val + once k.val = 1 := by decide
    exact test ⟨p.hits 5 x,Nat.lt_succ_of_le (p.ceiling 5 x)⟩

theorem minimal (h : p.returns 5) :
    (five (Fintype.card X) (p.count 1 id)).idle ≤ p.count 5 miss := by
  obtain ⟨d,_,ha,hb,hc⟩ := p.winding h
  simp only [five]
  omega

theorem mandatory (h : p.returns 5) (ha : Fintype.card X = 4 * p.count 1 id)
    (ht : p.count 5 (full 5) = 0) : Fintype.card X ≤ 16 * p.count 5 miss := by
  obtain ⟨d,_,_,hb,hc⟩ := p.winding h
  omega

end Distinctions.Observer.EncounterCycle.Track
