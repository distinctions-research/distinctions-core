module

public import Distinctions.Return.Damage
public import Distinctions.Return.Diagonal
public import Distinctions.Return.Scalar
public import Distinctions.Return.Survival

@[expose] public section

/-!
# Survival and return, Proposition 1 and the finite part of Proposition 2

Parallel accounting is needed only for independent scalar blocks. The
choice of a one-use readout is explicit. Its amplitude construction is in
Scalar. The scale is common to all W and all challenge lengths.
-/
noncomputable section
namespace Distinctions.Return
open Matrix FiniteMatrixQuantum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : Op ι → ℝ} {d : ℂ → ℝ}

structure Meter (D : Op ι → ℝ) (d : ℂ → ℝ) : Prop where
  cut : Cut D
  parallel : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = 1) → D (diagonal z) = ∑ i, d (z i)
  single : OneUse d
  null : d 1 = 0
  nonneg : ∀ z, ‖z‖ = 1 → 0 ≤ d z

theorem Meter.classify (h : Meter D d) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ z : ℂ, ‖z‖ = 1 → d z = c * (1 - z.re)) ∧
      ∀ W : Op ι, Wᴴ * W = 1 → D W = c * damage W := by
  obtain ⟨c,hc,hs⟩ := h.single.calibrate h.null h.nonneg
  refine ⟨c,hc,hs,fun W hw => ?_⟩
  obtain ⟨U,z,hu,hz,he⟩ := unitary_diagonal W hw
  have hb : Uᴴ * W * U = diagonal z := by
    rw [he, ← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
  have hd : Cut (damage (ι:=ι)) := fun A B _ _ => cut_damage A B
  rw [← h.cut.frame hu hw, ← hd.frame hu hw, hb, h.parallel z hz]
  simp only [damage, trace_diagonal, Complex.re_sum]
  calc
    _ = ∑ i, c * (1 - (z i).re) := Finset.sum_congr rfl fun i _ => hs _ (hz i)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp

/-- No phase reference forces blindness on every unitary, in every slot. -/
theorem Meter.blind (h : Meter D d) (hs : ∀ z : ℂ, ‖z‖ = 1 → d z = d 1)
    (W : Op ι) (hw : Wᴴ * W = 1) : D W = 0 := by
  obtain ⟨c,_,hk,hD⟩ := h.classify
  have ha := hk (-1) (by simp)
  rw [no_reference h.null hs _ (by simp)] at ha
  simp at ha
  rw [hD W hw, show c = 0 by linarith, zero_mul]

/-- A nonzero scalar reading makes a perfect return rigid. -/
theorem Meter.rigid (h : Meter D d) (hs : ∃ z : ℂ, ‖z‖ = 1 ∧ d z ≠ 0)
    (W : Op ι) (hw : Wᴴ * W = 1) : D W = 0 ↔ W = 1 := by
  obtain ⟨c,_,hk,hD⟩ := h.classify
  obtain ⟨z,hz,hn⟩ := hs
  have hc : c ≠ 0 := by intro he; exact hn (by rw [hk z hz, he, zero_mul])
  rw [hD W hw, mul_eq_zero, or_iff_right hc, perfect hw]

/-- A witness for consistency of the meter conditions. -/
theorem half_meter : Meter (fun W : Op ι => damage W / 2) (fun z => (1 - z.re) / 2) := by
  refine ⟨fun A B _ _ => by rw [cut_damage], ?_, ?_, by simp, ?_⟩
  · intro z _
    rw [damage, trace_diagonal, Complex.re_sum, ← Finset.sum_div, Finset.sum_sub_distrib]
    simp
  · exact ⟨1/2, -1/2, 0, fun z _ => by ring⟩
  · intro z hz
    exact div_nonneg (sub_nonneg.mpr (hz ▸ Complex.re_le_norm z)) (by norm_num)

/-- One calibration works for every finite distribution of readiness labels.
The entrywise slope of the unnormalized transition weight is an input. -/
theorem Meter.response {κ : Type} [Fintype κ] [DecidableEq κ] (h : Meter D d) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (W : Op ι), Wᴴ * W = 1 →
      ∀ (T : ℝ → Matrix κ κ ℝ) (B : Matrix κ κ ℝ),
      (∀ i j, HasDerivAt (fun t => T t i j) (-D W * B i j) 0) →
      ∀ m : ℕ, 0 < trace (T 0 ^ m) →
        survival T m 0 = 1 ∧ HasDerivAt (fun t => -Real.log (survival T m t))
          ((m:ℝ) * coefficient (T 0) B m * (c * damage W)) 0 := by
  obtain ⟨c,hc,_,hD⟩ := h.classify
  refine ⟨c,hc,fun W hw T B ht m hp => ?_⟩
  rw [← hD W hw]
  exact survival_deriv (D W) ht m hp

end Distinctions.Return
