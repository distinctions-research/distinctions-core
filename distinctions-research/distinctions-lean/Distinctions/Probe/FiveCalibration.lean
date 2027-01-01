module

public import Distinctions.Probe.FiveMotion
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Opposing pulses in the all-plane rotation model

*One Local Probe* §§20–21, 22D. The argument handles arbitrary orthogonal
frames fixing the blank. The contribution of the extra rotation planes
is kept in the exact finite-scale formula, then disappears in the limit.
-/

noncomputable section
namespace Distinctions.Probe.Five
open Quartic Real Filter Topology

variable {I : Type} [Zero I] [DecidableEq I] [Fintype I]

abbrev Frame (I : Type) [Fintype I] := {W : History I // W.val blank = blank}

def base : Frame I := ⟨⟨1, fun _ => rfl⟩,rfl⟩

def tangent (F : Frame I) (z : State I) :=
  F.val.val (J (F.val.val.symm z))

def ray (F : Frame I) := tangent F blank

def pulse (F : Frame I) (t : ℝ) : Move I := F.val.val * turn t * F.val.val⁻¹

def compareFrames (F G : Frame I) (t : ℝ) := pulse F t (pulse G (-t) blank)

theorem pulse_action (F : Frame I) (t : ℝ) (z : State I) :
    pulse F t z = cos t • z + sin t • tangent F z := by
  change F.val.val (spin t (F.val.val.symm z)) = _
  rw [spin, map_add, map_smul, map_smul, LinearEquiv.apply_symm_apply]
  rfl

theorem cancel (F : Frame I) (t : ℝ) : compareFrames F F t = blank := by
  rw [compareFrames, pulse, pulse, ← LinearEquiv.mul_apply]
  have he : (turn t : Move I) * turn (-t) = 1 := by
    rw [← turn_add, add_neg_cancel]
    exact LinearEquiv.ext spin_zero
  rw [mul_assoc, ← mul_assoc (F.val.val⁻¹), ← mul_assoc (F.val.val⁻¹),
    inv_mul_cancel, one_mul, ← mul_assoc, mul_assoc F.val.val, he, mul_one, mul_inv_cancel]
  rfl

theorem compare_exact (F G : Frame I) (t : ℝ) :
    compareFrames F G t = (cos t * cos t) • blank +
      sin t • (cos t • (ray F - ray G) - sin t • tangent F (ray G)) := by
  have h (z w : State I) (a b : ℝ) :
      tangent F (a • z + b • w) = a • tangent F z + b • tangent F w := by
    simp only [tangent, map_add, map_smul]
  rw [compareFrames, pulse_action G, pulse_action F, cos_neg, sin_neg, h]
  simp only [ray, smul_add, smul_sub, smul_smul, mul_neg, neg_smul, smul_neg, mul_comm (cos t) (sin t)]
  abel

omit [Zero I] [DecidableEq I] in
theorem readout_homogeneous (K : I → I → ℝ) (z : State I) (a b : ℝ) :
    readout K (a • blank + b • z) = b^4 * readout K z := by
  have he (x : I → ℝ) : energy (b • x) = b^2 * energy x := by
    simp [energy, mul_pow, Finset.mul_sum]
  have hm (x y : I → ℝ) : mixed K (b • x) (b • y) = b^4 * mixed K x y := by
    simp only [mixed, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [readout, blank, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_zero, zero_add, click, he, hm]
  ring

omit [Zero I] [DecidableEq I] in
theorem continuous_readout (K : I → I → ℝ) : Continuous (readout K) := by
  unfold readout click energy mixed
  fun_prop

/-- Opposing readings divided by four times the single-pulse rate. -/
def comparison (F G : Frame I) (K : I → I → ℝ) (t : ℝ) :=
  readout K (compareFrames F G t) / (4 * (sin t)^4)

theorem comparison_limit (F G : Frame I) (K : I → I → ℝ) {t : ℕ → ℝ}
    (hn : ∀ n, sin (t n) ≠ 0)
    (hc : Tendsto (fun n => cos (t n)) atTop (𝓝 1))
    (hs : Tendsto (fun n => sin (t n)) atTop (𝓝 0)) :
    Tendsto (fun n => comparison F G K (t n)) atTop (𝓝 (readout K (ray F - ray G) / 4)) := by
  have ht : Tendsto (fun n => cos (t n) • (ray F - ray G) -
      sin (t n) • tangent F (ray G)) atTop (𝓝 (ray F - ray G)) := by
    simpa using (hc.smul (tendsto_const_nhds (x := ray F - ray G))).sub
      (hs.smul (tendsto_const_nhds (x := tangent F (ray G))))
  apply (((continuous_readout K).tendsto _).comp ht |>.div_const 4).congr'
  refine Eventually.of_forall fun n => ?_
  simp only [comparison, compare_exact, readout_homogeneous, Function.comp_apply]
  have h := hn n
  field_simp

  ring

omit [Zero I] [DecidableEq I] in
private theorem energy_perm (p : Equiv.Perm I) (z : I → ℝ) : energy (z ∘ p) = energy z :=
  Equiv.sum_comp p (fun i => z i^2)

/-- Swap the two classes and permute the labels in both. -/
def marker (p : Equiv.Perm I) : Frame I :=
  let W : Move I := {
    toFun z := (z.1,z.2.2 ∘ p,z.2.1 ∘ p)
    invFun z := (z.1,z.2.2 ∘ p.symm,z.2.1 ∘ p.symm)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := by intro z; ext <;> simp
    right_inv := by intro z; ext <;> simp }
  ⟨⟨W, fun z => by
    change normSq (z.1,z.2.2 ∘ p,z.2.1 ∘ p) = _
    simp only [normSq,energy_perm]
    ring⟩,rfl⟩

omit [Zero I] [DecidableEq I] in
theorem marker_invariant (K : I → I → ℝ) (p : Equiv.Perm I)
    (hs : ∀ i j, K i j = K j i) (hp : ∀ i j, K (p i) (p j) = K i j) (z : State I) :
    readout K ((marker p).val.val z) = readout K z := by
  change click K (z.2.2 ∘ p) (z.2.1 ∘ p) = _
  rw [relabel p hp,exchange hs]
  rfl

theorem ray_base : ray (base : Frame I) = ((0,0),atLabel 0 1,0) := by
  change J blank = _
  ext <;> simp [J,blank,atLabel]

theorem ray_marker (p : Equiv.Perm I) :
    ray (marker p) = ((0,0),0,atLabel (p.symm 0) 1) := by
  have he : ray (marker p) = (marker p).val.val (ray base) := rfl
  rw [he, ray_base]
  change ((0,0),(0 : I → ℝ) ∘ p, atLabel 0 1 ∘ p) = _
  ext <;> simp [atLabel, Equiv.eq_symm_apply]

omit [Zero I] [Fintype I] in
private theorem neg_at (i : I) : -(atLabel i 1) = atLabel i (-1) := by
  ext; simp [atLabel, apply_ite]

theorem base_marker_rate (K : I → I → ℝ) (p : Equiv.Perm I) :
    readout K (ray base - ray (marker p)) / 4 = (1 + K 0 (p.symm 0)) / 4 := by
  rw [ray_base,ray_marker]
  simp only [readout,Prod.snd_sub, Prod.fst_sub, sub_zero, zero_sub, neg_at, click_atLabel]
  ring

theorem marker_base_rate (K : I → I → ℝ) (p : Equiv.Perm I) :
    readout K (ray (marker p) - ray base) / 4 = (1 + K 0 (p.symm 0)) / 4 := by
  rw [ray_base,ray_marker]
  simp only [readout,Prod.snd_sub, Prod.fst_sub, sub_zero, zero_sub, neg_at, click_atLabel]
  ring

theorem marker_marker_rate (K : I → I → ℝ) (p q : Equiv.Perm I) (h : p.symm 0 ≠ q.symm 0) :
    readout K (ray (marker p) - ray (marker q)) / 4 = 1/2 := by
  rw [ray_marker,ray_marker]
  have he := same_class h 1 (-1)
  have hzero (y : I → ℝ) : mixed K 0 y = 0 := by simp [mixed]
  simp only [readout,Prod.fst_sub,Prod.snd_sub,sub_self]
  simp only [sub_eq_add_neg,neg_at,click,hzero,mul_zero,add_zero]
  rw [← total, he]
  norm_num

end Distinctions.Probe.Five
