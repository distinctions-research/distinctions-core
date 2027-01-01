module

public import Distinctions.Blind.Selection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Phase-free velocities of admissible one-wing paths

Differentiate at identity. The three real components are exactly the
traceless skew part in quaternion coordinates. Already two independent
phase-free velocities force a maximally mixed marginal. At that marginal
all three coordinate velocities have unitary witnessing paths.
-/
noncomputable section
namespace Distinctions.Blind
open Matrix FiniteMatrixQuantum

abbrev Direction := Fin 3 → ℝ

def velocity (B : Qubit) : Direction :=
  ![((B 0 0).im - (B 1 1).im) / 2, (B 0 1).re, (B 0 1).im]

def Tangent (A B : Qubit) : Prop :=
  ∃ U : ℝ → Qubit, U 0 = 1 ∧ (∀ t, Preserves A (U t)) ∧
    ∀ i j, HasDerivAt (fun t => U t i j) (B i j) 0

variable {A B C : Qubit}

theorem Tangent.skew (h : Tangent A B) : Bᴴ = -B := by
  obtain ⟨U,h₀,hu,hd⟩ := h
  have hh : Bᴴ * U 0 + (U 0)ᴴ * B = 0 := by
    ext i j
    have hv : HasDerivAt (fun t => ((U t)ᴴ * U t) i j) ((Bᴴ * U 0 + (U 0)ᴴ * B) i j) 0 := by
      simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
      refine HasDerivAt.sum fun k _ => ?_
      have hc : HasDerivAt (fun t => star (U t k i)) (star (B k i)) 0 :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (hd k i)
      exact hc.mul (hd k j)
    simp only [(hu _).1] at hv
    exact hv.unique (hasDerivAt_const _ _)
  simpa [h₀,eq_neg_iff_add_eq_zero] using hh

theorem Tangent.commutes (h : Tangent A B) :
    partialTrace (joint A) * B = B * partialTrace (joint A) := by
  obtain ⟨U,_,hu,hd⟩ := h
  let M := partialTrace (joint A)
  have e (t : ℝ) : M * U t = U t * M := ((preserves_iff _ _).mp (hu t)).2.symm
  ext i j
  have h₁ : HasDerivAt (fun t => (M * U t) i j) ((M * B) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.sum fun k _ => (hd k j).const_mul _
  have h₂ : HasDerivAt (fun t => (U t * M) i j) ((B * M) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.sum fun k _ => (hd i k).mul_const _
  simp only [e] at h₁
  exact h₁.unique h₂

private theorem axes_skew (h : Bᴴ = -B) :
    (axis B 0).re = 0 ∧ (axis B 2).re = -(axis B 1).re ∧
      (axis B 2).im = (axis B 1).im := by
  have h₀ := congrArg (fun M : Qubit => (M 0 0).re) h
  have h₁ := congrArg (fun M : Qubit => (M 1 1).re) h
  have h₂ := congrArg (fun M : Qubit => M 1 0) h
  simp [Complex.star_def,Complex.ext_iff] at h₀ h₁ h₂
  simp [axis]
  exact ⟨by linarith,by linarith [h₂.1],by linarith [h₂.2]⟩

theorem velocity_parallel (hb : Bᴴ = -B) (hc : Cᴴ = -C) (h : B * C = C * B)
    (i j : Fin 3) : velocity B i * velocity C j = velocity C i * velocity B j := by
  rw [commute_iff] at h
  have h₀ := congrArg Complex.re (h 0 1)
  have h₁ := congrArg Complex.im (h 0 1)
  have h₂ := congrArg Complex.im (h 1 2)
  obtain ⟨rb,xb,yb⟩ := axes_skew hb
  obtain ⟨rc,xc,yc⟩ := axes_skew hc
  simp only [Complex.mul_re,Complex.mul_im,rb,rc,xb,yb,xc,yc] at h₀ h₁ h₂
  simp [axis] at h₀ h₁ h₂
  fin_cases i <;> fin_cases j <;> simp [velocity] <;>
    first | ring1 | linear_combination h₀ / 2 | linear_combination -h₀ / 2 |
      linear_combination h₁ / 2 | linear_combination -h₁ / 2 |
      linear_combination h₂ / 2 | linear_combination -h₂ / 2

theorem two_velocities {i j : Fin 3} (h : Density (joint A))
    (hb : Tangent A B) (hc : Tangent A C)
    (he : velocity B i * velocity C j ≠ velocity C i * velocity B j) :
    partialTrace (joint A) = mixed := by
  apply zero_axis h.partialTrace.normalized
  intro k
  by_contra hk
  exact he (velocity_parallel hb.skew hc.skew
    (abelian hb.commutes hc.commutes ⟨k,hk⟩) i j)

def pureAxis (v : Direction) : Axis := ![0,v 0,v 1,v 2]
def generator (v : Direction) := quat (pureAxis v)
def circular (v : Direction) (t : ℝ) : Qubit :=
  (Real.cos t : ℂ) • (1 : Qubit) + (Real.sin t : ℂ) • generator v

theorem velocity_generator (v : Direction) : velocity (generator v) = v := by
  funext i
  fin_cases i <;> simp [velocity,generator,pureAxis,quat]

theorem unit_tangent (ha : partialTrace (joint A) = mixed)
    (v : Direction) (hv : ∑ i, v i ^ 2 = 1) : Tangent A (generator v) := by
  refine ⟨circular v,by simp [circular],fun t => ?_,fun i j => ?_⟩
  · rw [preserves_iff,ha]
    apply mixed_local
    let r : Axis := ![Real.cos t,Real.sin t * v 0,Real.sin t * v 1,Real.sin t * v 2]
    have he : circular v t = quat r := by
      ext a b
      apply Complex.ext
      all_goals fin_cases a <;> fin_cases b <;>
        simp [circular,generator,pureAxis,r,quat,one_apply,-Complex.ofReal_cos,
          -Complex.ofReal_sin]
    rw [he]
    apply quat_unit
    rw [UnitAxis,dot_four]
    simp [r]
    rw [Fin.sum_univ_three] at hv
    linear_combination (Real.sin t)^2 * hv + Real.sin_sq_add_cos_sq t
  · have hc : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) 0 0 := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _
        (Real.hasDerivAt_cos (0:ℝ))
    have hs : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) 1 0 := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _
        (Real.hasDerivAt_sin (0:ℝ))
    simpa [circular] using (hc.mul_const ((1:Qubit) i j)).add (hs.mul_const (generator v i j))

def e (k : Fin 3) : Direction := fun i => if k = i then 1 else 0

theorem e_unit (k : Fin 3) : ∑ i, e k i ^ 2 = 1 := by
  simp [e]

theorem full_velocity_iff (h : Density (joint A)) :
    (∀ v : Direction, ∑ i, v i ^ 2 = 1 → ∃ B, Tangent A B ∧ velocity B = v) ↔
      partialTrace (joint A) = mixed := by
  constructor
  · intro hall
    obtain ⟨B,hb,eb⟩ := hall _ (e_unit 0)
    obtain ⟨C,hc,ec⟩ := hall _ (e_unit 1)
    exact two_velocities (i:=0) (j:=1) h hb hc (by simp [eb,ec,e])
  · exact fun ha v hv => ⟨_,unit_tangent ha v hv,velocity_generator v⟩

end Distinctions.Blind
