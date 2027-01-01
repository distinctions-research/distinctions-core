module

public import Distinctions.Blind.Tangent

@[expose] public section

/-!
# Optimal weakest response of three infinitesimal contacts

The cost is the sum of squares of the three phase-free velocities.
At fixed cost the optimal uniform lower bound is one third the cost.
Its equality case forces pointwise isotropy. This is a statement about
the quadratic response on the real three-dimensional tangent model.
Realizability by a particular hardware contact is a separate question.
-/

noncomputable section
namespace Distinctions.Blind
open Matrix FiniteMatrixQuantum Finset

abbrev Frame := Fin 3 → Direction

def sizeSq (x : Direction) := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

def score (F : Frame) (x : Direction) : ℝ :=
  ∑ a, (F a 0 * x 0 + F a 1 * x 1 + F a 2 * x 2) ^ 2

def budget (F : Frame) : ℝ := ∑ a, sizeSq (F a)

def Lower (F : Frame) (c : ℝ) : Prop := ∀ x, c * sizeSq x ≤ score F x

def Attainable (A : Qubit) (F : Frame) : Prop :=
  ∀ a, ∃ B, Tangent A B ∧ velocity B = F a

theorem score_basis (x : Direction) : score e x = sizeSq x := by
  simp [score,e,Fin.sum_univ_three,sizeSq]

theorem budget_basis : budget e = 3 := by
  have hs (i : Fin 3) : sizeSq (e i) = 1 := by
    simpa [Fin.sum_univ_three,sizeSq] using e_unit i
  norm_num [budget,hs,Fin.sum_univ_three]

theorem budget_eq (F : Frame) :
    budget F = score F (e 0) + score F (e 1) + score F (e 2) := by
  simp [budget,score,sizeSq,e,sum_add_distrib]

variable {F : Frame} {c : ℝ} {A : Qubit}

theorem Lower.bound (h : Lower F c) : 3 * c ≤ budget F := by
  rw [budget_eq]
  have h₀ := h (e 0)
  have h₁ := h (e 1)
  have h₂ := h (e 2)
  simp [sizeSq,e] at h₀ h₁ h₂
  linarith

private def flipX (x : Direction) : Direction := ![-x 0,x 1,x 2]
private def flipY (x : Direction) : Direction := ![x 0,-x 1,x 2]
private def flipZ (x : Direction) : Direction := ![x 0,x 1,-x 2]

private theorem average (F : Frame) (x : Direction) :
    score F x + score F (flipX x) + score F (flipY x) + score F (flipZ x) =
      4 * (score F (e 0) * x 0 ^ 2 + score F (e 1) * x 1 ^ 2 + score F (e 2) * x 2 ^ 2) := by
  simp [score,e,flipX,flipY,flipZ,← sum_add_distrib, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem Lower.isotropy (h : Lower F c) (hb : budget F ≤ 3 * c) (x : Direction) :
    score F x = c * sizeSq x := by
  rw [budget_eq] at hb
  have he (i : Fin 3) : c ≤ score F (e i) := by
    have hh : sizeSq (e i) = 1 := by
      simpa [Fin.sum_univ_three,sizeSq] using e_unit i
    simpa [hh] using h (e i)
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he 2
  have t := average F x
  rw [show score F (e 0) = c by linarith, show score F (e 1) = c by linarith,
      show score F (e 2) = c by linarith, ← mul_add, ← mul_add, ← sizeSq] at t
  have hx := h (flipX x)
  have hy := h (flipY x)
  have hz := h (flipZ x)
  rw [show sizeSq (flipX x) = sizeSq x by simp [flipX,sizeSq]] at hx
  rw [show sizeSq (flipY x) = sizeSq x by simp [flipY,sizeSq]] at hy
  rw [show sizeSq (flipZ x) = sizeSq x by simp [flipZ,sizeSq]] at hz
  linarith [h x]

theorem responsive_mixed (ha : Density (joint A)) (hf : Attainable A F)
    (h : Lower F c) (hc : 0 < c) : partialTrace (joint A) = mixed := by
  obtain ⟨i,hi⟩ : ∃ i, F i 0 ≠ 0 := by
    by_contra! hn
    have t := h (e 0)
    simp [sizeSq,score,e,hn] at t
    linarith
  by_contra hn
  obtain ⟨C,hC,ec⟩ := hf i
  have hp (j : Fin 3) : F j 0 * F i 1 = F i 0 * F j 1 := by
    obtain ⟨B,hB,eb⟩ := hf j
    by_contra he
    exact hn (two_velocities (i:=0) (j:=1) ha hB hC (by rwa [eb,ec]))
  let x : Direction := ![F i 1,-F i 0,0]
  have ht : score F x = 0 := by
    apply sum_eq_zero
    intro j _
    simp [x,hp j]
    ring
  have hpos : 0 < sizeSq x := by
    simp [sizeSq,x]
    nlinarith [sq_pos_of_ne_zero hi]
  exact not_le_of_gt (mul_pos hc hpos) ((h x).trans_eq ht)

theorem optimum_iff (ha : Density (joint A)) :
    (∃ F, Attainable A F ∧ budget F ≤ 3 ∧ Lower F 1) ↔ OrderWitness A := by
  rw [order_iff ha]
  constructor
  · rintro ⟨F,hf,_,hl⟩
    exact responsive_mixed ha hf hl one_pos
  · intro hm
    exact ⟨e,fun i => ⟨_,unit_tangent hm _ (e_unit i),velocity_generator _⟩,
      budget_basis.le,fun x => by simp [score_basis]⟩

/-- Changing the clock of a permitted path rescales its derivative. -/
theorem Tangent.rescale {B : Qubit} (h : Tangent A B) (t : ℝ) : Tangent A (t • B) := by
  obtain ⟨U,h₀,hu,hd⟩ := h
  refine ⟨fun s => U (t*s),by simp [h₀],fun _ => hu _,fun i j => ?_⟩
  have ht : HasDerivAt (fun s : ℝ => t*s) t 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul t
  exact (hd i j).scomp_of_eq 0 ht (by simp)

theorem velocity_rescale (B : Qubit) (t : ℝ) :
    velocity (t • B) = t • velocity B := by
  funext i
  fin_cases i <;> simp [velocity]
  ring

theorem score_rescale (F : Frame) (t : ℝ) (x : Direction) :
    score (t • F) x = t ^ 2 * score F x := by
  simp [score,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem budget_rescale (F : Frame) (t : ℝ) :
    budget (t • F) = t ^ 2 * budget F := by
  simp only [budget_eq,score_rescale]
  ring

/-- At every positive cost the upper bound is attained exactly on the
order-sensitive branch. The witnesses are actual derivatives at identity. -/
theorem sharp_iff (ha : Density (joint A)) (hc : 0 < c) :
    (∃ F, Attainable A F ∧ budget F = 3 * c ∧ Lower F c) ↔ OrderWitness A := by
  rw [order_iff ha]
  constructor
  · rintro ⟨F,hf,_,hl⟩
    exact responsive_mixed ha hf hl hc
  · intro hm
    refine ⟨Real.sqrt c • e, fun i => ⟨_,(unit_tangent hm _ (e_unit i)).rescale
      (Real.sqrt c),?_⟩,?_,fun x => ?_⟩
    · rw [velocity_rescale,velocity_generator]
      rfl
    · rw [budget_rescale,Real.sq_sqrt hc.le,budget_basis,mul_comm]
    · rw [score_rescale,Real.sq_sqrt hc.le,score_basis]

end Distinctions.Blind
