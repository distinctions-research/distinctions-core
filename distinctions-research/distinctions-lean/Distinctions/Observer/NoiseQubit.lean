module

public import Mathlib.Tactic.LinearCombination
public import Distinctions.Observer.NoiseWordExample
public import Distinctions.Dimension.Bloch

@[expose] public section

/-!
# When a qubit channel preserves a plane

An antipodal pair preserved at full distance forces a relation between
every Kraus matrix and the two endpoint projections. Two independent
directions force all Kraus overlaps to commute with every matrix.
-/

noncomputable section
namespace Distinctions.Observer.NoiseWord

open Matrix Module FiniteMatrixQuantum Memory.Bloch NNReal
open scoped ComplexOrder

variable {ι : Type*} (P : Noise ι Space)

/-- Finite Kraus representation on physical inputs only. -/
def HasKraus (i : ι) : Prop := ∃ (n : ℕ) (K : Fin n → Qubit),
    ∀ x : Space, ‖x‖ ≤ 1 → ∑ j, K j * rho x * (K j)ᴴ = rho (P.step i x)

private theorem zero_products {n : ℕ} (D : Fin n → Qubit)
    (hz : ∑ i, D i * (D i)ᴴ = 0) (i : Fin n) : D i = 0 := by
  ext a b
  have h := congrArg (fun M : Qubit => M a a) hz
  simp only [Matrix.sum_apply, Matrix.zero_apply] at h
  change ∑ j, ∑ c, D j a c * star (D j a c) = 0 at h
  have hn (j c) : 0 ≤ D j a c * star (D j a c) := mul_star_self_nonneg _
  have ht := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Finset.sum_nonneg fun c _ => hn j c)).mp h i (Finset.mem_univ _)
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => hn i c)).mp ht b (Finset.mem_univ _)
  simpa using he

private theorem kill {n : ℕ} (K : Fin n → Qubit) (A B : Qubit)
    (ha : A.IsHermitian) (hp : A*A = A) (hb : B.IsHermitian) (h : B*B = B)
    (hk : ∑ j, K j * A * (K j)ᴴ = B) (j : Fin n) : (1-B)*K j*A = 0 := by
  apply zero_products (fun t => (1-B)*K t*A) _ j
  change ∑ t, (1-B)*K t*A*((1-B)*K t*A)ᴴ = 0
  have he (t : Fin n) :
      (1-B)*K t*A*((1-B)*K t*A)ᴴ = (1-B)*(K t*A*(K t)ᴴ)*(1-B) := by
    rw [conjTranspose_mul, ha.eq, conjTranspose_mul, conjTranspose_sub,
      conjTranspose_one, hb.eq, ← Matrix.mul_assoc, Matrix.mul_assoc _ A A, hp]
    simp only [Matrix.mul_assoc]
  simp_rw [he]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hk, Matrix.sub_mul, Matrix.one_mul, h,
    sub_self, Matrix.zero_mul]

private theorem flip (x : Space) : rho (-x) = 1 - rho x := by
  ext i j
  apply Complex.ext
  all_goals fin_cases i <;> fin_cases j <;> simp [rho,one_apply] <;> ring

private theorem shift {i : ι} (x : Space) (hx : ‖x‖ = 1)
    (hm : x ∈ intact P [i]) :
    ‖P.step i x‖ = 1 ∧ P.step i (-x) = -(P.step i x) := by
  have hh := antipodes (act P [i]) x
  rw [show ‖(act P [i]).linear x‖ = ‖x‖ from hm, hx, mul_one] at hh
  change dist (P.step i x) (P.step i (-x)) = 2 at hh
  rw [dist_eq_norm] at hh
  have ha := P.valid i x hx.le
  have hb := P.valid i (-x) (by simp [hx])
  have hd := parallelogram_law_with_norm ℝ (P.step i x) (P.step i (-x))
  rw [hh] at hd
  have hz : P.step i x + P.step i (-x) = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (P.step i x), norm_nonneg (P.step i (-x))]
  exact ⟨by linarith [norm_sub_le (P.step i x) (P.step i (-x))], eq_neg_of_add_eq_zero_left
    (by rwa [add_comm])⟩

private theorem intertwines {i : ι} {n : ℕ} (K : Fin n → Qubit)
    (hk : ∀ x : Space, ‖x‖ ≤ 1 → ∑ j, K j * rho x * (K j)ᴴ = rho (P.step i x))
    (x : Space) (hx : ‖x‖ = 1) (hm : x ∈ intact P [i]) (j : Fin n) :
    K j * rho x = rho (P.step i x) * K j := by
  obtain ⟨hy, hf⟩ := shift P x hx hm
  have hx' : ‖-x‖ = 1 := by simpa using hx
  have hy' : ‖P.step i (-x)‖ = 1 := by simp [hf, hy]
  have a := kill K _ _ (hermitian _) (projection _ hx)
    (hermitian _) (projection _ hy) (hk x hx.le) j
  have b := kill K _ _ (hermitian _) (projection _ hx')
    (hermitian _) (projection _ hy') (hk (-x) hx'.le) j
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero] at a
  rw [hf, flip, flip, sub_sub_cancel, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at b
  exact a.trans b.symm


private theorem slice (S : Submodule ℝ Space) (hs : 1 < finrank ℝ S) (k : Fin 3) :
    ∃ x : Space, ‖x‖ = 1 ∧ x ∈ S ∧ x k = 0 := by
  let L := (EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap.comp S.subtype
  have h : ¬Function.Injective L := by
    intro hi
    apply not_le_of_gt hs
    simpa using LinearMap.finrank_le_finrank_of_injective hi
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨a,b,he,hne⟩ := h
  let x : Space := (a-b : S)
  have hx : x ≠ 0 := by
    intro hz
    exact hne (sub_eq_zero.mp (Subtype.ext hz))
  have hz : x k = 0 := by
    change L (a-b) = 0
    rw [map_sub, he, sub_self]
  have hp := norm_pos_iff.mpr hx
  exact ⟨‖x‖⁻¹ • x, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'],
    S.smul_mem _ (a-b).property, by simp [hz]⟩

private theorem entries {x : Space} {B : Qubit} (he : rho x * B = B * rho x) :
    (rho x 0 0 - rho x 1 1) * B 0 1 = rho x 0 1 * (B 0 0 - B 1 1) ∧
    (rho x 0 0 - rho x 1 1) * B 1 0 = rho x 1 0 * (B 0 0 - B 1 1) ∧
    rho x 0 1 * B 1 0 = rho x 1 0 * B 0 1 := by
  have hh (i j) := congrArg (fun A : Qubit => A i j) he
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hh
  refine ⟨?_,?_,?_⟩
  · linear_combination hh 0 1
  · linear_combination -hh 1 0
  · linear_combination hh 0 0

private theorem off {x : Space} (hx : ‖x‖ = 1) (hz : x 2 = 0) :
    rho x 0 1 ≠ 0 := by
  intro he
  have a := congrArg Complex.re he
  have b := congrArg Complex.im he
  simp [rho] at a b
  have h : x = 0 := by
    ext i
    fin_cases i <;> simp [a,b,hz]
  simp [h] at hx

private theorem diff (x : Space) : rho x 0 0 - rho x 1 1 = (x 2 : ℂ) := by
  apply Complex.ext <;> simp [rho]
  ring

private theorem scalar (S : Submodule ℝ Space) (hs : 1 < finrank ℝ S) (B : Qubit)
    (hb : ∀ x : Space, ‖x‖ = 1 → x ∈ S → rho x * B = B * rho x) :
    B = B 0 0 • (1 : Qubit) := by
  obtain ⟨x,hx,mx,hz⟩ := slice S hs 2
  have he := (entries (hb x hx mx)).1
  rw [diff, hz, Complex.ofReal_zero, zero_mul] at he
  have hd := sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (off hx hz))
  have a : B 1 0 = B 0 1 := by
    obtain ⟨y,hy,my,hy0⟩ := slice S hs 1
    obtain ⟨h1,h2,h3⟩ := entries (hb y hy my)
    by_cases h : y 2 = 0
    · rw [show rho y 1 0 = rho y 0 1 by simp [rho,hy0]] at h3
      exact mul_left_cancel₀ (off hy h) h3
    rw [diff, hd, sub_self, mul_zero] at h1 h2
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h) (h2.trans h1.symm)
  have b : B 1 0 = -(B 0 1) := by
    obtain ⟨y,hy,my,hy0⟩ := slice S hs 0
    obtain ⟨h1,_,h3⟩ := entries (hb y hy my)
    by_cases h : y 2 = 0
    · rw [show rho y 1 0 = -rho y 0 1 by apply Complex.ext <;> simp [rho,hy0],
        neg_mul, ← mul_neg] at h3
      exact mul_left_cancel₀ (off hy h) h3
    rw [diff, hd, sub_self, mul_zero] at h1
    rw [a, (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr h), neg_zero]
  have hz' := (self_eq_neg ℂ ℂ).mp (a.symm.trans b)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [one_apply,hd,a,hz']

private theorem mult {n : ℕ} (K : Fin n → Qubit)
    (hu : ∑ j, K j * (K j)ᴴ = 1) (A : Qubit) (ha : A * A = A)
    (hc : ∀ i j, A * ((K i)ᴴ * K j) = ((K i)ᴴ * K j) * A) :
    (∑ j, K j * A * (K j)ᴴ) * (∑ j, K j * A * (K j)ᴴ) =
      ∑ j, K j * A * (K j)ᴴ := by
  have step (i j : Fin n) :
      K i * A * (K i)ᴴ * (K j * A * (K j)ᴴ) =
        K i * (K i)ᴴ * (K j * A * (K j)ᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (K i)ᴴ (K j), ← Matrix.mul_assoc A, hc,
      Matrix.mul_assoc, ← Matrix.mul_assoc A A, ha, Matrix.mul_assoc]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, step]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, hu, Matrix.one_mul]

private theorem unital {i : ι} {n : ℕ} (K : Fin n → Qubit)
    (hk : ∀ x : Space, ‖x‖ ≤ 1 → ∑ j, K j * rho x * (K j)ᴴ = rho (P.step i x))
    (x : Space) (hx : ‖x‖ = 1) :
    ∑ j, K j * (K j)ᴴ = rho (P.step i x) + rho (P.step i (-x)) := by
  rw [← hk x hx.le, ← hk (-x) (by simp [hx]), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Matrix.add_mul, ← Matrix.mul_add, flip, add_sub_cancel, Matrix.mul_one]

theorem preserves {i : ι} (hk : HasKraus P i)
    (hs : 1 < finrank ℝ (intact P [i])) (x : Space) (hx : ‖x‖ = 1) :
    ‖(P.step i).linear x‖ = 1 := by
  obtain ⟨n,K,h⟩ := hk
  have hc (j l : Fin n) : (K j)ᴴ * K l = ((K j)ᴴ * K l) 0 0 • (1 : Qubit) := by
    apply scalar _ hs
    intro y hy my
    have a := congrArg Matrix.conjTranspose (intertwines P K h y hy my j)
    rw [conjTranspose_mul, conjTranspose_mul, (hermitian _).eq, (hermitian _).eq] at a
    rw [← Matrix.mul_assoc, a, Matrix.mul_assoc, ← intertwines P K h y hy my l, Matrix.mul_assoc]
  obtain ⟨z,hz,mz,_⟩ := slice _ hs 0
  have hu := unital P K h z hz
  rw [(shift P z hz mz).2, flip, add_sub_cancel] at hu
  have hp : ‖P.step i x‖ = 1 := by
    apply (projection_iff _).mp
    rw [← h x hx.le]
    apply mult K hu _ (projection _ hx)
    intro j l
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
  have hb := unital P K h x hx
  rw [hu] at hb
  have hf : P.step i (-x) = -(P.step i x) := by
    apply injective
    rw [flip, hb, add_sub_cancel_left]
  have hh := antipodes (P.step i) x
  rw [hf, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat, hp] at hh
  linarith

/-- No axis-rank premise is needed for channels in Kraus form. -/
theorem three_qubit (h : LosesEach P) (hk : ∀ i, HasKraus P i) :
    ∃ (w : List ι) (q : ℝ≥0), w.length ≤ 3 ∧ ContractingWith q (act P w) := by
  by_cases hl : ∃ i, finrank ℝ (intact P [i]) ≤ 1
  · obtain ⟨i,hi⟩ := hl
    exact three_steps P h hi
  have all (w : List ι) (x : Space) (hx : ‖x‖ = 1) : ‖(act P w).linear x‖ = 1 := by
    induction w generalizing x with
    | nil => exact hx
    | cons i w ih =>
      exact ih _ (preserves P (hk i) (lt_of_not_ge fun hi => hl ⟨i,hi⟩) x hx)
  obtain ⟨x,hx⟩ : (Metric.sphere (0:Space) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  rw [Metric.mem_sphere, dist_zero_right] at hx
  obtain ⟨w,hw⟩ := h x hx
  rw [antipodes, all w x hx, mul_one] at hw
  exact (lt_irrefl _ hw).elim

namespace Example

/-- Two copies of the half-scaled sign matrix implement the turn.
This redundant Kraus representation avoids choosing a square root. -/
def operators (b : Bool) : Fin 2 → Qubit :=
  if b then fun _ => !![⟨1/2,0⟩,⟨1/2,0⟩;⟨1/2,0⟩,⟨-1/2,0⟩]
  else ![!![1,0;0,0],!![0,0;0,1]]

theorem trace_preserving (b : Bool) :
    ∑ i, (operators b i)ᴴ * operators b i = (1 : Qubit) := by
  ext i j
  apply Complex.ext
  all_goals cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply] <;>
    norm_num [operators, one_apply, Complex.mul_re, Complex.mul_im, Complex.star_def]

theorem hasKraus (b : Bool) : HasKraus device b := by
  refine ⟨2, operators b, ?_⟩
  intro x _
  cases b
  · change ∑ j, operators false j * rho x * (operators false j)ᴴ = rho (dephase x)
    ext i j
    apply Complex.ext
    all_goals fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply] <;>
      simp [rho, operators, dephase, xyz, Complex.mul_re, Complex.mul_im, Complex.star_def]
  · change ∑ j, operators true j * rho x * (operators true j)ᴴ = rho (turn x)
    ext i j
    apply Complex.ext
    all_goals fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply] <;>
      simp [rho, operators, turn, xyz, Complex.mul_re, Complex.mul_im, Complex.star_def] <;> ring

theorem loses : LosesEach device := by
  intro x _
  exact ⟨[false,true,false], by rw [reset, reset, dist_self]; norm_num⟩

end Example
end Distinctions.Observer.NoiseWord
