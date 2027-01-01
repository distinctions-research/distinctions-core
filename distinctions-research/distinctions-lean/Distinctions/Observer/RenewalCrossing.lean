module

public import Distinctions.Observer.RenewalLayout

@[expose] public section

/-!
# Five consecutive encounters with marks in motion

Shell i meets j at stroke i+j. The lower marks repeat 011. The
upper stream can change the choice at every mobile pair after
strokes divisible by three. Every choice can be different at every
such update. Both streams use the same local flag comparison as in
the static model, evaluated at the actual stroke of the crossing.
-/

namespace Distinctions.Observer.Renewal.Sweep

theorem selected {l : ℤ} (hp : pivot l = true) (b : Bool) :
    bit l b = true ∨ bit (l+1) b = true := by
  cases b <;> simp [bit,hp]

theorem spacing_at (i : ℤ) (d : Fin 2) (x : Tape) (hx : stable x i = true) :
    stable x (i + d.val + 1) = false := by
  by_contra h
  have hs := spacing (residue i) (x (i/3)) (x ((i+d.val+1)/3)) d
  rw [align,add_assoc,rotate,show bit (i%69) (x (i/3)) = bit i (x (i/3))
    by simpa using rotate i 0 (x (i/3))] at hs
  rw [← add_assoc] at hs
  obtain ⟨hp,hd,hne⟩ := hs hx (Bool.eq_true_of_not_eq_false h)
  have hm := clock (i := i) (by simpa [pivot] using hp)
  exact hne (congrArg x (by omega))

theorem snapshot (x : Tape) : Legal (stable x) := by
  intro i
  refine ⟨fun hi => ⟨?_,?_⟩,?_⟩
  · simpa using spacing_at i 0 x hi
  · simpa [add_assoc] using spacing_at i 1 x hi
  rcases cover i with ⟨j,h⟩|⟨j,h⟩
  · exact ⟨j,by simp [stable,bit,h]⟩
  have m := clock h
  rcases selected h (x ((i+j.val)/3)) with h₁|h₁
  · exact ⟨⟨j.val,by omega⟩,h₁⟩
  · refine ⟨⟨j.val+1,by omega⟩,?_⟩
    change bit (i+((j.val+1 : ℕ):ℤ)) (x ((i+((j.val+1 : ℕ):ℤ))/3)) = true
    rw [show i+((j.val+1 : ℕ):ℤ) = i+j.val+1 by omega,
      show (i+j.val+1)/3 = (i+j.val)/3 by omega]
    exact h₁

abbrev Choices := ℤ → Tape
def lower (j : ℤ) : Bool := decide (j%3 ≠ 0)
def upper (q : Choices) (t : ℤ) : Tape := stable (q ((t-1)/3))
def meet (q : Choices) (i j : ℤ) := MotionRank.gate (upper q (i+j)) lower i j

theorem bottom : MotionRank.Stock lower false := by
  constructor
  · intro i hi
    simp [lower] at hi ⊢
    omega
  · intro i
    refine ⟨3*((i+2)/3),by omega,by omega,?_⟩
    simp [lower]

theorem same (q : Choices) (i j : ℤ) :
    meet q i j ↔ upper q (i+j) i = lower j :=
  MotionRank.decision (snapshot _).stock bottom i j

/-- Lower j scans the pair on two successive strokes. If it needs
a one, those strokes must have the same choice on this pair. -/
theorem lower_deadline (q : Choices) (i j : ℤ) :
    ∃ k, i ≤ k ∧ k < i+5 ∧ meet q k j := by
  by_cases hj : j%3 = 0
  · obtain ⟨a,h⟩ := blank i
    refine ⟨i+a.val,by omega,by omega,(same _ _ _).mpr ?_⟩
    simp [lower,hj,upper,stable,h]
  rw [show (∃ k, i ≤ k ∧ k < i+5 ∧ meet q k j) ↔
      ∃ k, i ≤ k ∧ k < i+5 ∧ upper q (k+j) k = true by
        simp_rw [same,show lower j = true by simp [lower,hj]]]
  rcases cover i with ⟨a,h⟩|⟨a,h⟩
  · exact ⟨i+a.val,by omega,by omega,by simp [upper,stable,bit,h]⟩
  have hm := clock h
  let k := i+a.val
  rcases selected h (q ((k+j-1)/3) (k/3)) with h₁|h₁
  · exact ⟨k,by dsimp [k]; omega,by dsimp [k]; omega,h₁⟩
  · refine ⟨k+1,by dsimp [k]; omega,by dsimp [k]; omega,?_⟩
    have hp : k%3 = 0 := hm
    unfold upper stable
    rw [show (k+1+j-1)/3 = (k+j-1)/3 by omega,show (k+1)/3 = k/3 by omega]
    exact h₁

end Distinctions.Observer.Renewal.Sweep
