module

public import Spacetime.ForestProbe
public import Spacetime.AccessVolume

/-!
# How much can a repeated signature hide?

We only charge for labels separated by the probe. Within a class the
programs, targets and fidelities may all differ. Choose the most successful
member of each occupied class, then take a weighted bound on those members.
The contact example below needs a compatibility condition between the phase
test and the offsets. It does not identify them by definition.
-/
@[expose] public section
noncomputable section
namespace ClassCost
open Finset ForestProbe Switches Distinctions Distinctions.Recursion.C12
open scoped TensorProduct
variable {X C : Type} [Fintype X] [Fintype C] [DecidableEq C]

abbrev Used (q : X → C) := ↥(univ.image q)

def mass (q : X → C) (w : X → ℝ) (z : C) : ℝ := ∑ x with q x = z, w x

/-- A lower bound for all priors, with repeated or correlated labels. -/
theorem grouped (q : X → C) (w F : X → ℝ) (d : ℝ)
    (hw : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1) (hd : 0 ≤ d)
    (test : ∀ s : Used q → X, (∀ z, q (s z) = z.val) →
      ∑ z, (max 0 (2 * F (s z) - 1)) ^ 2 ≤ d) :
    (max 0 (2 * (∑ x, w x * F x) - 1)) ^ 2 ≤ (∑ z, mass q w z ^ 2) * d := by
  have best (z : Used q) : ∃ i, q i = z.val ∧ ∀ j, q j = z.val → F j ≤ F i := by
    obtain ⟨j, hj, e⟩ := mem_image.mp z.property
    obtain ⟨i, hi, hi'⟩ := exists_max_image (univ.filter fun x => q x = z.val) F
      ⟨j,mem_filter.mpr ⟨hj,e⟩⟩
    exact ⟨i, (mem_filter.mp hi).2, fun y hy => hi' y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩
  choose s hs top using best
  let W := fun z : Used q => mass q w z.val
  have regroup (f : X → ℝ) : ∑ z : Used q, mass q f z.val = ∑ x, f x := by
    rw [sum_coe_sort (univ.image q) (mass q f)]
    exact sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem q hi) f
  have hW (z) : 0 ≤ W z := sum_nonneg fun x _ => hw x
  have htotal : ∑ z, W z = 1 := (regroup w).trans ht
  have weighted := weighted_cost_of_sum W (fun z => F (s z)) hW htotal (test s hs)
  have bestavg : ∑ x, w x * F x ≤ ∑ z, W z * F (s z) := by
    rw [← regroup (fun x => w x * F x)]
    refine sum_le_sum fun z _ => ?_
    unfold W mass
    rw [sum_mul]
    exact sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (top z x (mem_filter.mp hx).2) (hw x)
  have square : ∑ z, W z ^ 2 ≤ ∑ z, mass q w z ^ 2 := by
    unfold W
    rw [sum_coe_sort (univ.image q) (fun z => mass q w z ^ 2)]
    exact sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  refine le_trans ?_ (weighted.trans (mul_le_mul_of_nonneg_right square hd))
  exact pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl (by linarith only [bestavg])) 2

def Priced (q : X → C) (F : X → ℝ) (d : ℝ) : Prop :=
  ∀ w : X → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    (max 0 (2 * (∑ i, w i * F i) - 1)) ^ 2 ≤ (∑ z, mass q w z ^ 2) * d

/-- Read the same collision probability from the staggered contact experiment.
The phase gates associated with unequal offsets must be distinguished. -/
theorem offset {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : G → G) (x : G) (F : G → ℝ) (d : ℝ)
    (h : Priced (fun y => D y - y) F d) :
    (max 0 (2 * ((∑ y, F y) / Fintype.card G) - 1)) ^ 2 ≤
      2 * Crossover.mean D x * d := by
  let w := fun _ : G => 1 / (Fintype.card G : ℝ)
  have hm : (Fintype.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have ht : ∑ y, w y = 1 := by simp [w,hm]
  have hf (z) : mass (fun y => D y - y) w z = Crossover.frequency D z := by
    simp [mass,w,Crossover.frequency,div_eq_mul_inv]
  have t := h w (fun _ => by unfold w; positivity) ht
  have he : ∑ y, w y * F y = (∑ y, F y) / Fintype.card G := by
    rw [sum_div]
    exact sum_congr rfl fun y _ => by unfold w; ring
  simp_rw [hf, he] at t
  rw [Crossover.mean_eq, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  exact t

variable {A P H : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ A] [FiniteDimensional ℂ P]

def scores (p : X → P) (T : P →ₗᵢ[ℂ] H) (L : X → A →ₗ[ℂ] H) : X → ℝ :=
  fun x => fidelity (L x) (T (p x))

theorem from_probe (q : X → C)
    (p : X → P) (hp : ∀ i, ‖p i‖ = 1) (T : P →ₗᵢ[ℂ] H)
    (U : H →ₗᵢ[ℂ] H) (R : X → H →ₗᵢ[ℂ] H) (L : X → A →ₗ[ℂ] H)
    (agree : agrees U R L)
    (orth : ∀ s : Used q → X, (∀ z, q (s z) = z.val) →
      orthTests (fun z => p (s z)) T (fun z => R (s z))) :
    Priced q (scores p T L) (Module.finrank ℂ P) := by
  intro w hw ht
  refine grouped q w _ _ hw ht (Nat.cast_nonneg _) ?_
  intro s hs
  have loc : ∀ z, (LinearMap.range (L (s z))).HasOrthogonalProjection :=
    fun z => finite_projects _ (by infer_instance)
  refine sum_cost (fun z => p (s z)) (fun z => hp _) T U (fun z => R (s z))
    (fun z => LinearMap.range (L (s z))) ?_ (orth s hs)
  intro z u hu
  obtain ⟨e, rfl⟩ := LinearMap.mem_range.mp hu
  exact agree _ e

variable {S W : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]

attribute [local irreducible] orthTests prepared scores Priced fibre ref gate bell state agrees in
/-- The class may forget anything except the distinction being charged.
Choosing q to be the parity itself always works, including on cycles. -/
theorem graph (q : X → C) (l r : E → V) (m : X → E → Bit)
    (compat : ∀ i j, parity l r (m i) = parity l r (m j) → q i = q j)
    (b : OrthonormalBasis (V → Bit) ℂ S) (w : OrthonormalBasis (V → Bit) ℂ W)
    (g : (V → Bit) → Bit) (c : ℂ) (h : ‖bell b w c‖ = 1)
    (D : W ⊗[ℂ] P →ₗᵢ[ℂ] W ⊗[ℂ] A) (p : X → P) (hp : ∀ x, ‖p x‖ = 1) :
    Priced q (scores (A := A) (H := S ⊗[ℂ] (W ⊗[ℂ] A)) p
      (prepared (S := S) (W := W) (E := A) (P := P) D (bell b w c) h)
      (fun x => fibre A (state b w c (gate l r (m x) g)))) (Module.finrank ℂ P) := by
  refine from_probe (A := A) (H := S ⊗[ℂ] (W ⊗[ℂ] A)) q p hp
    (prepared (S := S) (W := W) (E := A) (P := P) D (bell b w c) h)
    (((signed w (flipAll V) (fun _ => 0)).rTensor A).lTensor S)
    (fun x => (ref b (gate l r (m x) g)).rTensor (W ⊗[ℂ] A))
    (fun x => fibre A (state b w c (gate l r (m x) g))) ?_ ?_
  · unfold agrees
    exact fun x => good (A := A) b w c (gate l r (m x) g)
  · intro s hs
    have uniq : Function.Injective (parity l r ∘ (fun z => m (s z))) := by
      intro i j e
      exact Subtype.ext ((hs i).symm.trans ((compat (s i) (s j) e).trans (hs j)))
    exact codes (S := S) (W := W) (A := A) (P := P) (X := Used q)
      l r (fun z => m (s z)) uniq b w g c h D (fun z => p (s z)) (fun z => hp _)

section Uniform

/-- A guarantee for each individual history allows a different test prior.
Give every occupied class equal mass, regardless of its size. -/
theorem floor_price [Nonempty X] (q : X → C) (F : X → ℝ) (d f : ℝ)
    (priced : Priced q F d) (service : ∀ x, f ≤ F x) :
    ((univ.image q).card : ℝ) * (max 0 (2 * f - 1)) ^ 2 ≤ d := by
  let B := univ.image q
  let K : ℝ := B.card
  have pos : 0 < K := Nat.cast_pos.mpr (card_pos.mpr (univ_nonempty.image q))
  let n := fun z => ((univ.filter fun x => q x = z).card : ℝ)
  let w := fun x => (1 / K) / n (q x)
  have hw : ∀ x, 0 ≤ w x := by intro x; unfold w n; positivity
  have law (z : C) : mass q w z = if z ∈ B then 1 / K else 0 := by
    have supp : 0 < n z ↔ z ∈ B := by
      simp [n,B,Nat.cast_pos,card_pos,Finset.Nonempty]
    have nn : 0 ≤ n z := Nat.cast_nonneg _
    calc
      _ = ∑ _x ∈ univ.filter (fun x => q x = z), (1 / K) / n z := by
        refine sum_congr rfl fun x hx => ?_
        rw [show w x = (1 / K) / n (q x) from rfl, (mem_filter.mp hx).2]
      _ = n z * ((1 / K) / n z) := by rw [sum_const,nsmul_eq_mul]
      _ = _ := by
        split
        next h => exact mul_div_cancel₀ _ (supp.mpr h).ne'
        next h => rw [le_antisymm (not_lt.mp (mt supp.mp h)) nn,zero_mul]
  have ht : ∑ i, w i = 1 := by
    rw [← sum_fiberwise univ q w]
    change ∑ z, mass q w z = 1
    simp_rw [law]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_div_cancel₀ _ pos.ne'
  have squares : ∑ z, mass q w z ^ 2 = 1 / K := by
    simp_rw [law, ite_pow, zero_pow (by decide : 2 ≠ 0)]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    change K * (1 / K) ^ 2 = _
    field_simp
  have avg : f ≤ ∑ i, w i * F i := calc
    _ = ∑ i, w i * f := by rw [← sum_mul,ht,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (service i) (hw i)
  have h := priced w hw ht
  rw [squares, one_div, inv_mul_eq_div] at h
  rw [mul_comm]
  refine (le_div_iff₀ pos).mp (le_trans ?_ h)
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith only [avg])) 2

open OffsetVolume AccessVolume

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- With a fidelity floor, even rare offsets pay in full. -/
theorem contact_price (D : G → G) {a : G} (orbit : Cycle a)
    (F : G → ℝ) (d f : ℝ) (h : Priced (fun y => D y - y) F d) (hf : ∀ y, f ≤ F y) :
    meanContacts D orbit * (max 0 (2 * f - 1)) ^ 2 ≤ 2 * d := by
  rw [contacts_law,mul_assoc]
  exact mul_le_mul_of_nonneg_left (floor_price _ _ _ _ h hf) (by norm_num)

/-- A large static ball costs program dimension, without a single-cycle assumption. -/
theorem volume_price (D : G → G) (a center : G) {k r : ℕ}
    (large : (2 * r + 1) ^ k < (ball a D center r).card)
    (F : G → ℝ) (d f : ℝ) (h : Priced (fun y => D y - y) F d) (hf : ∀ y, f ≤ F y) :
    (k : ℝ) * (max 0 (2 * f - 1)) ^ 2 ≤ d := by
  have lower : k ≤ (offsets D).card := by
    by_contra! few
    have small := Nat.pow_le_pow_right (n := 2 * r + 1) (by omega) few
    exact (not_lt_of_ge ((volume a D center r).trans small)) large
  have lk : (k : ℝ) ≤ (offsets D).card := by exact_mod_cast lower
  exact (mul_le_mul_of_nonneg_right lk (sq_nonneg _)).trans (floor_price _ _ _ _ h hf)

end Uniform
end ClassCost
