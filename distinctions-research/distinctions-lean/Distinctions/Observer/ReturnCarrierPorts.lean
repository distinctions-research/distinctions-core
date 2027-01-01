module

public import Distinctions.Observer.ReturnCarrierSplit

@[expose] public section

/-!
# The three occupied ports

Use a single excitation as a witness to participation. The final
identity on the full eight amplitudes is proved separately in delivery.
-/

noncomputable section
namespace Distinctions.Observer.ReturnCarrier
open Complex Real

abbrev first : Word := (true,false,false)
abbrev second : Word := (false,true,false)
abbrev third : Word := (false,false,true)

def excited : State := fun w => if w = first then 1 else 0

def weight (U : Gate) (w : Word) := Complex.normSq (U excited w)

/-- Three coefficients on the physical ports. -/
theorem weights (l : List (ℝ × ℝ)) (legs : (l.map Prod.snd).sum = π / 3)
    (d : ℝ) (offset : d = π / 3 - (l.map Prod.fst).sum) :
    weight (run l) first = (Real.cos d ^ 2 + 4 * Real.sin d ^ 2) / 9 ∧
    weight (run l) second = (4 * Real.cos d ^ 2 + Real.sin d ^ 2) / 9 ∧
    weight (run l) third = 4 / 9 := by
  have amp (w : Word) : run l excited w =
      (Real.cos d : ℂ) * excited w + ((Real.sin d : ℂ)*I) * A excited w -
      ((2/3 : ℂ) * ((Real.cos d : ℂ) + (Real.sin d : ℂ)*I)) * K excited w := by
    rw [at_split l legs d offset]
    rfl
  have k : K excited first = 1 ∧ K excited second = 1 ∧ K excited third = 1 := by
    change (0:ℂ) + 1 + 0 = 1 ∧ (1:ℂ) + 0 + 0 = 1 ∧ (0:ℂ) + 0 + 1 = 1
    norm_num
  have p : A excited first = 0 ∧ A excited second = 1 ∧ A excited third = 0 :=
    ⟨rfl,rfl,rfl⟩
  have q : excited first = 1 ∧ excited second = 0 ∧ excited third = 0 :=
    ⟨rfl,rfl,rfl⟩
  have norm (a b : ℝ) : Complex.normSq ((a : ℂ) + b*I) = a^2 + b^2 := by
    simp [Complex.normSq_apply, sq]
  unfold weight
  rw [amp first, amp second, amp third, k.1, k.2.1, k.2.2, p.1, p.2.1, p.2.2,
    q.1, q.2.1, q.2.2]
  refine ⟨?_,?_,?_⟩
  · convert norm (Real.cos d / 3) (-2 * Real.sin d / 3) using 1
    · congr 1; push_cast; ring
    · ring
  · convert norm (-2 * Real.cos d / 3) (Real.sin d / 3) using 1
    · congr 1; push_cast; ring
    · ring
  · convert norm (-2 * Real.cos d / 3) (-2 * Real.sin d / 3) using 1
    · congr 1; push_cast; ring
    · linarith [Real.sin_sq_add_cos_sq d]

theorem no_spectator (l : List (ℝ × ℝ)) (legs : (l.map Prod.snd).sum = π / 3) :
    1 / 9 ≤ weight (run l) first ∧ 1 / 9 ≤ weight (run l) second ∧
    weight (run l) third = 4 / 9 := by
  obtain ⟨a,b,c⟩ := weights l legs _ rfl
  let d := π / 3 - (l.map Prod.fst).sum
  refine ⟨?_,?_,c⟩
  · linarith [Real.sin_sq_add_cos_sq d, sq_nonneg (Real.sin d)]
  · linarith [Real.sin_sq_add_cos_sq d, sq_nonneg (Real.cos d)]

theorem centered (l : List (ℝ × ℝ)) (legs : (l.map Prod.snd).sum = π / 3)
    (direct : (l.map Prod.fst).sum = π / 12) :
    weight (run l) first = 5 / 18 ∧ weight (run l) second = 5 / 18 ∧
    weight (run l) third = 4 / 9 := by
  obtain ⟨a,b,c⟩ := weights l legs (π/4) (by rw [direct]; ring)
  have equal : Real.sin (π/4) = Real.cos (π/4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have square := Real.sin_sq_add_cos_sq (π / 4)
  rw [equal] at a b square
  exact ⟨by linarith, by linarith, c⟩

theorem without_helper : weight (pulse A (π / 6)) second = 1 / 4 := by
  have amp : pulse A (π / 6) excited second = ((-1/2 : ℂ) * I) := by
    have p := turn swap_twice (-(π/6))
    rw [neg_neg, Real.sin_neg, Real.sin_pi_div_six] at p
    rw [p]
    change (Real.cos (-(π/6)) : ℂ) * 0 + ((↑(-(1/2 : ℝ)) : ℂ) * I) * 1 = _
    push_cast
    ring
  rw [weight, amp, map_mul]
  norm_num

end Distinctions.Observer.ReturnCarrier
